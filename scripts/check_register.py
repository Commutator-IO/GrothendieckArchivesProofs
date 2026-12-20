#!/usr/bin/env python3
"""Check the register of *Vers une géométrie des formes* (docs/geometrie-des-formes).

(a) Every Lean name cited in backticks on a `**Lean:**` line of a chapter document, or in the
    Lean column of a chapter's status table, is declared in one of the files
    `Grothendieck/Order/Folder156_*.lean`. A cited name `A.b` matches a declaration whose fully
    qualified name is `A.b` or ends with `.A.b` (namespaces and dotted names are tracked).
(b) The totals by status, recomputed from the nine status tables, are those of the README.

Run from the repository root: `python3 scripts/check_register.py`. Exit code 1 on failure.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs" / "geometrie-des-formes"
LEAN = sorted((ROOT / "Grothendieck" / "Order").glob("Folder156_*.lean"))

STATUSES = ["proved", "corrected", "refuted", "partial", "not formalised", "ready", "gap",
            "suspect"]

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|structure|class|abbrev|instance|inductive)\s+([^\s:({\[]+)")
FIELD = re.compile(r"^\s+([A-Za-z_][\w'₀-₉]*)\s*:")


def lean_names():
    """Fully qualified names declared in the Lean files (structure fields included)."""
    names = set()
    for path in LEAN:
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


def status_of(cell):
    c = cell.strip().strip("*").lower()
    for st in STATUSES:
        if c.startswith(st):
            return st
    return None


def chapter_tables():
    """Yield (file, rows) for the status table of each chapter document."""
    for path in sorted(DOCS.glob("chapter-*.md")):
        rows = []
        lines = path.read_text(encoding="utf-8").splitlines()
        header = None
        for line in lines:
            if line.startswith("| No. | Page | Label |"):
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


def main():
    names = lean_names()
    errors = []
    cited = 0

    totals = {}
    for path, rows in chapter_tables():
        if not rows:
            errors.append(f"{path.name}: no status table found")
        counts = dict.fromkeys(STATUSES, 0)
        for r in rows:
            st = status_of(r.get("Status", ""))
            if st is None:
                errors.append(f"{path.name}: row {r.get('No.')}: unknown status {r.get('Status')!r}")
            else:
                counts[st] += 1
            for tok in backticked(r.get("Lean", "")):
                if is_lean_name(tok):
                    cited += 1
                    if not resolves(tok, names):
                        errors.append(f"{path.name}: row {r.get('No.')}: `{tok}` not declared")
        m = re.match(r"chapter-(\d)-", path.name)
        totals[f"156-{m.group(1)}"] = (counts, len(rows))
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if "**Lean:**" in line:
                for tok in backticked(line.split("**Lean:**", 1)[1]):
                    if is_lean_name(tok):
                        cited += 1
                        if not resolves(tok, names):
                            errors.append(f"{path.name}:{i}: `{tok}` not declared")

    # (b) the README totals
    readme = (DOCS / "README.md").read_text(encoding="utf-8").splitlines()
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
    grand = dict.fromkeys(STATUSES, 0)
    grand_n = 0
    for folder, (counts, n) in sorted(totals.items()):
        for st in STATUSES:
            grand[st] += counts[st]
        grand_n += n
        row = seen.get(folder)
        if row is None:
            errors.append(f"README: no totals row for {folder}")
            continue
        for st in STATUSES:
            if row.get(st, 0) != counts[st]:
                errors.append(f"README {folder}: {st} {row.get(st, 0)}, tables give {counts[st]}")
        if row.get("total") != n:
            errors.append(f"README {folder}: total {row.get('total')}, tables give {n}")
    row = seen.get("Total")
    if row is None:
        errors.append("README: no Total row")
    else:
        for st in STATUSES:
            if row.get(st, 0) != grand[st]:
                errors.append(f"README Total: {st} {row.get(st, 0)}, tables give {grand[st]}")
        if row.get("total") != grand_n:
            errors.append(f"README Total: total {row.get('total')}, tables give {grand_n}")

    print(f"{len(LEAN)} Lean files, {len(names)} declarations; {cited} citations checked; "
          f"{grand_n} statements: " + ", ".join(f"{st} {grand[st]}" for st in STATUSES))
    if errors:
        print("\n".join(errors))
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
