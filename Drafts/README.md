# Drafts waiting for Lean v4.37

Files here are **not built** (no Lake library includes `Drafts/`) and **not checked**: they record
statements to iterate on once the repository moves to Lean v4.37 and can require Tau Ceti main.
They contain deliberate `sorry`s. Move a file into a library only when it builds without them.

- `KostantAllTypes.lean`: Grothendieck's question to Kostant (folder 123, pp. 21–22) in every
  type, with Tau Ceti's Chevalley groups (`KostantAllPairsOpposite D`). The answers outside type
  `A` are on main as concrete matrix theorems: yes in `B₂` and `G₂` (PR #256), no in `B₃` and
  `C₃` (PR #262). What remains here is the comparison between the Tau Ceti statement and those
  matrix statements: Kostant's cyclic element and the apposition torus `T'` in Tau Ceti, and the
  reading of Borels and of general position as stabilisers and opposition of flags.
