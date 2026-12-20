#!/usr/bin/env python3
"""Check the registers of docs/geometrie-des-formes and docs/theorie-des-motifs.

For each register:

(a) Every Lean name cited in backticks on a `**Lean:**` line of a chapter document, or in the
    Lean column of a chapter's status table, is declared in one of the register's Lean files
    (`Grothendieck/Order/Folder156_*.lean` for *Vers une géométrie des formes*, the files
    `Grothendieck/*/Folder10*.lean` to `Folder18*.lean` for *Théorie des motifs*). A cited name
    `A.b` matches a declaration whose fully qualified name is `A.b` or ends with `.A.b`
    (namespaces and dotted names are tracked). A status-table Lean cell that contains the word
    « Mathlib » cites Mathlib and is not checked. Every Lean name cited in backticks in a register's
    `versions.md` (the comparison of the drafts, not counted in the totals) is checked too. A status table is a table whose header starts
    with `| No. | Page |` and has a `Status` column (other columns may come in between).
(b) The totals by status, recomputed from the chapters' status tables, are those of the README.
    For *Théorie des motifs* the README table is filled only when all eight chapters exist: a row
    that is written is checked, a chapter without a row is reported as pending, and the Total row
    is required once every chapter is there.

Run from the repository root: `python3 scripts/check_register.py`. Exit code 1 on failure.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

STATUSES_156 = ["proved", "corrected", "refuted", "partial", "not formalised", "ready", "gap",
                "suspect"]
STATUSES_MOTIFS = ["proved", "corrected", "refuted", "partial", "not formalised", "conjecture",
                   "reading to check", "ready", "gap", "suspect"]

MOTIF_FOLDERS = {1: "10", 2: "11", 3: "12", 4: "13", 5: "14", 6: "15", 7: "16", 8: "18"}
MOTIF_LEAN = re.compile(r"Folder(1[0-8])(?![0-9_])")

REGISTERS = [
    {
        "name": "geometrie-des-formes",
        "docs": ROOT / "docs" / "geometrie-des-formes",
        "lean": sorted((ROOT / "Grothendieck" / "Order").glob("Folder156_*.lean")),
        "statuses": STATUSES_156,
        "folder": lambda num: f"156-{num}",
        "chapters": 9,
        "partial_totals": False,
    },
    {
        "name": "theorie-des-motifs",
        "docs": ROOT / "docs" / "theorie-des-motifs",
        "lean": sorted(p for p in (ROOT / "Grothendieck").glob("*/Folder1*.lean")
                       if MOTIF_LEAN.match(p.name)),
        "statuses": STATUSES_MOTIFS,
        "folder": lambda num: MOTIF_FOLDERS[num],
        "chapters": len(MOTIF_FOLDERS),
        "partial_totals": True,
    },
]

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|structure|class|abbrev|instance|inductive)\s+([^\s:({\[]+)")
FIELD = re.compile(r"^\s+([A-Za-z_][\w'₀-₉]*)\s*:")


def lean_names(files):
    """Fully qualified names declared in the Lean files (structure fields included)."""
    names = set()
    for path in files:
        stack = []  # entries: ("ns", [parts]) or ("sec", None)
        in_comment = 0
        struct = None
        for raw in path.read_text(encoding="utf-8").splitlines():
            line = raw
            # skip block comments and docstrings
            if in_comment:
                in_comment += line.count("/-") - line.count("-/")
                continue
            if line.lstrip().startswith("/-"):
                in_comment = line.count("/-") - line.count("-/")
                continue
            s = line.strip()
            m = re.match(r"namespace\s+(\S+)", s)
            if m:
                stack.append(("ns", m.group(1).split(".")))
                struct = None
                continue
            m = re.match(r"(?:noncomputable\s+)?section\b", s)
            if m:
                stack.append(("sec", None))
                continue
            if re.match(r"end\b", s):
                if stack:
                    stack.pop()
                struct = None
                continue
            prefix = [p for kind, parts in stack if kind == "ns" for p in parts]
            m = DECL.match(line)
            if m:
                name = m.group(1)
                full = ".".join(prefix + name.split("."))
                names.add(full)
                struct = full if re.search(r"\b(structure|class)\b", line) else None
                continue
            if struct and line.startswith("  ") and not line.startswith("    "):
                f = FIELD.match(line)
                if f:
                    names.add(struct + "." + f.group(1))
            elif s and not line.startswith(" "):
                struct = None
    return names


def resolves(cited, names):
    return any(n == cited or n.endswith("." + cited) for n in names)


def backticked(text):
    return re.findall(r"`([^`]+)`", text)


def is_lean_name(tok):
    return re.fullmatch(r"[A-Za-z_][\w'₀-₉!?]*(\.[A-Za-z_\w'₀-₉!?]+)*", tok) is not None \
        and not tok.endswith(".lean")


def status_of(cell, statuses):
    c = cell.strip().strip("*").lower()
    for st in statuses:
        if c.startswith(st):
            return st
    return None


def chapter_tables(docs):
    """Yield (file, rows) for the status table of each chapter document."""
    for path in sorted(docs.glob("chapter-*.md")):
        rows = []
        lines = path.read_text(encoding="utf-8").splitlines()
        header = None
        for line in lines:
            if line.startswith("| No. | Page |") and "| Status |" in line:
                header = [c.strip() for c in line.strip("|").split("|")]
                continue
            if header is not None:
                if not line.startswith("|"):
                    header = None
                    continue
                if set(line.replace("|", "").strip()) <= set("-: "):
                    continue
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                rows.append(dict(zip(header, cells)))
        yield path, rows


def check(reg):
    """Check one register; return the list of errors."""
    statuses = reg["statuses"]
    names = lean_names(reg["lean"])
    errors = []
    cited = 0

    totals = {}
    for path, rows in chapter_tables(reg["docs"]):
        if not rows:
            errors.append(f"{path.name}: no status table found")
        counts = dict.fromkeys(statuses, 0)
        for r in rows:
            st = status_of(r.get("Status", ""), statuses)
            if st is None:
                errors.append(f"{path.name}: row {r.get('No.')}: unknown status {r.get('Status')!r}")
            else:
                counts[st] += 1
            lean_cell = r.get("Lean", "")
            # A cell that says « Mathlib » cites Mathlib, not this repository: not checked.
            for tok in ([] if "Mathlib" in lean_cell else backticked(lean_cell)):
                if is_lean_name(tok):
                    cited += 1
                    if not resolves(tok, names):
                        errors.append(f"{path.name}: row {r.get('No.')}: `{tok}` not declared")
        m = re.match(r"chapter-(\d+)-", path.name)
        totals[reg["folder"](int(m.group(1)))] = (counts, len(rows))
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if "**Lean:**" in line:
                for tok in backticked(line.split("**Lean:**", 1)[1]):
                    if is_lean_name(tok):
                        cited += 1
                        if not resolves(tok, names):
                            errors.append(f"{path.name}:{i}: `{tok}` not declared")

    # (a′) other documents of the register (versions.md): every Lean name cited in backticks
    for extra in ("versions.md",):
        path = reg["docs"] / extra
        if not path.exists():
            continue
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for tok in backticked(line):
                if is_lean_name(tok):
                    cited += 1
                    if not resolves(tok, names):
                        errors.append(f"{extra}:{i}: `{tok}` not declared")

    # (b) the README totals
    readme = (reg["docs"] / "README.md").read_text(encoding="utf-8").splitlines()
    head = None
    seen = {}
    for line in readme:
        if line.startswith("| Folder | proved |"):
            head = [c.strip().lower() for c in line.strip("|").split("|")]
            continue
        if head is not None:
            if not line.startswith("|"):
                head = None
                continue
            if set(line.replace("|", "").strip()) <= set("-: "):
                continue
            cells = [c.strip().strip("*") for c in line.strip().strip("|").split("|")]
            seen[cells[0]] = {h: (0 if c in ("·", "") else int(c)) for h, c in zip(head[1:], cells[1:])}
    complete = len(totals) == reg["chapters"]
    grand = dict.fromkeys(statuses, 0)
    grand_n = 0
    pending = []
    for folder, (counts, n) in sorted(totals.items()):
        for st in statuses:
            grand[st] += counts[st]
        grand_n += n
        row = seen.get(folder)
        if row is None:
            if reg["partial_totals"] and not complete:
                pending.append(folder)
            else:
                errors.append(f"README: no totals row for {folder}")
            continue
        for st in statuses:
            if row.get(st, 0) != counts[st]:
                errors.append(f"README {folder}: {st} {row.get(st, 0)}, tables give {counts[st]}")
        if row.get("total") != n:
            errors.append(f"README {folder}: total {row.get('total')}, tables give {n}")
    row = seen.get("Total")
    if row is None:
        if not (reg["partial_totals"] and not complete):
            errors.append("README: no Total row")
    else:
        if not complete:
            errors.append(f"README: Total row written with {len(totals)} of {reg['chapters']} chapters")
        for st in statuses:
            if row.get(st, 0) != grand[st]:
                errors.append(f"README Total: {st} {row.get(st, 0)}, tables give {grand[st]}")
        if row.get("total") != grand_n:
            errors.append(f"README Total: total {row.get('total')}, tables give {grand_n}")

    print(f"[{reg['name']}] {len(reg['lean'])} Lean files, {len(names)} declarations; "
          f"{cited} citations checked; {grand_n} statements: "
          + ", ".join(f"{st} {grand[st]}" for st in statuses))
    if reg["partial_totals"]:
        for folder, (counts, n) in sorted(totals.items()):
            print(f"  {folder}: " + ", ".join(f"{st} {counts[st]}" for st in statuses if counts[st])
                  + f"; total {n}")
        if pending:
            print("  totals pending in the README (chapters present: "
                  f"{len(totals)} of {reg['chapters']}): " + ", ".join(pending))
    return errors


def main():
    errors = []
    for reg in REGISTERS:
        errors += [f"[{reg['name']}] {e}" for e in check(reg)]
    if errors:
        print("\n".join(errors))
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
