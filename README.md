# ICPC 2026 Challenge 2 — Multi-Agent Collaboration Routing

A self-contained C++ heuristic solver for the Multi-Agent Collaboration Routing challenge. Given a problem instance on standard input, it prints a proposed agent ordering on standard output.

## Reported result

The author reports **889.469 points** and **rank 3,405 among 23,644 registrants** for this submission. This is a user-reported judge result, not independently reproduced here. See [benchmarks.md](benchmarks.md) for details and reproducibility notes.

## Approach

The solver combines precedence and position-window checks, constructive scheduling and cost repair, randomized simulated annealing, population-based beam repair, and local polishing. It checks prospective best solutions against the structural constraints and token budget. It is a heuristic: a feasible input does not guarantee the search will find a valid order in time. If the search fails to find one, it reports a feasibility failure on standard error and prints a fallback order that may be invalid.

## Build

Requires GCC with C++17 support. The source also uses GCC-specific extensions, including `<bits/stdc++.h>` and `__uint128_t`.

```bash
g++ -std=c++17 -O2 -pipe solver.cpp -o solver
```

## Run

```bash
./solver < input.txt > output.txt
```

Input and output formats are defined by the official problem statement. Diagnostics, when enabled, are written to standard error. A local run normally targets up to 4.70 seconds; actual runtime depends on the environment.

For a shorter local run on Linux/macOS or Git Bash:

```bash
MERGED_TL=1 ./solver < input.txt > output.txt
```

To enable diagnostics:

```bash
MERGED_LOG=1 ./solver < input.txt > output.txt
```

`MERGED_SEED` can be set to select the search seed. Wall-clock time limits can still lead to different outputs across runs and machines. The official scorer and test instances are not included; use the contest-provided tools and check their distribution terms before sharing them.

## Files

- `solver.cpp` — self-contained submission source.
- `benchmarks.md` — reported result and local testing notes.
- `LICENSE` — rights notice; no open-source license has been selected.
