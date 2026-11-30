"""Trim a RUP-only refutation and renumber hints for Lean 4.25's LRAT converter."""

from pathlib import Path
import sys


def trim(formula, raw, output):
    clauses = []
    for line in formula.read_text().splitlines():
        if line.startswith(("p ", "c")) or not line.strip():
            continue
        row = list(map(int, line.split()))
        if not row or row[-1] != 0 or 0 in row[:-1]:
            raise ValueError("expected canonical DIMACS with one clause per line")
        clauses.append(row[:-1])
    ids = {}
    for i, row in enumerate(clauses, 1):
        if not set(row).intersection(-x for x in row):
            ids[i] = len(ids) + 1
    learned = {}
    end = None
    for line in raw.read_text().splitlines():
        fields = line.split()
        if fields[1] == "d":
            continue
        index, *body = map(int, fields)
        sep = body.index(0)
        row, hints = body[:sep], body[sep+1:-1]
        if body[-1] != 0 or any(h <= 0 or h >= index for h in hints):
            raise ValueError("expected positive, backward RUP references")
        learned[index] = (row,hints)
        if not row:
            end = index
            break
    if end is None:
        raise ValueError("no empty clause")
    needed = set()
    pending = [end]
    while pending:
        key = pending.pop()
        if key in ids or key in needed:
            continue
        needed.add(key)
        pending.extend(learned[key][1])
    with output.open("w") as f:
        for key in sorted(needed):
            row,hints = learned[key]
            ids[key] = len(ids)+1
            print(ids[key], *row, 0, *(ids[h] for h in hints), 0, file=f)
    print(f"Trimmed {len(learned)} additions to {len(needed)}.")


if __name__ == "__main__":
    trim(*(Path(s) for s in sys.argv[1:]))
