# Supplement B · Complete Lean proofs

**Twelve holes suffice for packing cube nets in rectangles**  
周逸轩 (Yixuan Zhou) · 26 December 2026

[Question 1 and Conjecture 1 of Demaine, Demaine, Uehara, Uno and Winslow, §5](https://andrewwinslow.com/papers/cube-lncs21.pdf#page=11) concern the optimum number of uncovered cells when copies of any of eleven cube nets may be packed in a grid rectangle. The two results share the same definition of that optimum in this project.

## Inspect the statements

Start with [CubeNets.lean](CubeNets.lean) and [Cube12/Nets.lean](Cube12/Nets.lean). The project uses integer coordinates, with the origin in the upper left corner. A placement is a translation by any integer vector after a signed coordinate permutation. Repetitions are allowed. A list of placements is a packing if every placement is legal and the concatenated cell list has no repetitions. Containment in a board is imposed separately. Every cell of the board outside the union counts as a hole.

The predicate `Cube12.Fits w h g` asks for exactly `g` holes. The empty packing witnesses nonemptiness. `CubeNets.H` is defined by `Nat.find`, and `CubeNets.optimum` proves the minimum is attained. The main declaration in namespace `CubeNets` reads

```lean
theorem paper :
    (∀ w h : ℕ, 2 ≤ w → 2 ≤ h → H w h ≤ 12) ∧
    (∀ k : ℕ, 0 < k → H 6 (6*k) = 12) ∧
    IsGreatest {g | ∃ w h : ℕ, 2 ≤ w ∧ 2 ≤ h ∧ H w h = g} 12 :=
  ⟨upper, strip, sharp⟩
```

| Paper | Lean statements | What is proved |
|---|---|---|
| Definition of a packing | `CubeNets.legal_iff`, `packing_iff`, `rectangle_eq` | The two implementations have the same placements, packings and strip boards. |
| §2 and §3 | `Cube12.one_direction`, `four_checks`, `universal` | An exact cover at the initial parameters extends to the full infinite family. Every pair of side lengths at least two is covered. |
| Theorem 1 | `CubeNets.upper`, `sharp` | The common bound is 12, and some board needs 12. |
| §4 | `Strip6.make_plan`, `step_sound`, `no_plan`, `lower_from_table`, `lower` | A better strip packing would violate a finite invariant. |
| Theorem 2 | `Strip6.copies_holes`, `CubeNets.strip`, `CubeNets.max_nets` | At every positive multiple of six the minimum is 12 holes. The maximum of 6k − 2 nets is attained. |
| §5 | `CubeNets.example_6_18` | The 6 × 18 board requires 12 holes. |

The input tile set is the explicit list of eleven free cube nets. The packing theorems are formalized for exactly these shapes. The separate enumeration of hexominoes and the three-dimensional folding criterion are geometric cross-checks outside the formal statements. The proof of the universal bound uses all 52 templates and does not import the earlier 14-hole theorem.

## Full replay

Use a clean unpacked directory. Install Lean through [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. The first two commands fetch the pinned project dependencies and compiled mathlib cache. Run from this directory, preserving UTF-8 and LF endings. On systems where the Python executable is named `python3`, use that name in the last command.

```sh
lake update
lake exe cache get
lake env python -I -B verify.py --fresh
```

The project pins Lean 4.33.1 in `lean-toolchain` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` in `lakefile.toml`. The checked Lean build reported commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The cache must provide the top-level `Mathlib.olean` as well as its imported modules. If necessary, `lake build Mathlib` builds it locally.

The driver checks [SOURCES.sha256](SOURCES.sha256), follows imports from `CubeNets`, excludes previously built local modules and creates a fresh output directory. It invokes Lean sequentially with `-j 1 -s 65536 -T 3000000`, collects 112 explicit `#print axioms` results and runs `leanchecker -v --fresh CubeNets` with imports. A successful run ends with the following messages, with timing information on the last line.

```text
PASS fresh kernel replay of CubeNets with imports
PASS source hashes unchanged
PASS CubeNets.paper and CubeNets.max_nets
```

For inspection, `--build-dir DIR` preserves the outputs in a directory that must not yet exist. Omitting `--fresh` skips the second kernel pass. Plain `lake build CubeNets` is also available for interactive work. Run the dedicated command above to obtain the full audit.

The [public verification summary](reports/audit.txt) includes the check results and the axiom dependencies of all 112 declarations. The paper and both distributions use the same 55 checked Lean source files. Machine telemetry is omitted. All required versions are pinned in the project.

## Reproduce the finite data

This optional check needs only the Python standard library. The supplied generators compare recreated files with the distributed Lean sources. They leave the sources unchanged. Run with assertions enabled.

```sh
python -I -B verify_data.py
```

The script compares both formal tile lists with the independent orientation enumeration, the template data and the code printed in Appendix A. It recomputes the menu at every column and compares the **entire reachable state sets** from two implementations. See [the output](reports/reproduction.txt).

| Quantity | Value |
|---|---|
| Hexominoes up to translation, oriented cube nets, free cube nets | 216, 64, 11 |
| Horizontal templates, two-way templates, initial covers | 31, 21, 146 |
| Distinct anchored nets in columns 0–5 | 20, 44, 58, 54, 38, 10 |
| Triples and outgoing moves before expanding row residues | 38,264 and 81,275 |
| States and outgoing moves with row residues | 169,418 and 345,407 |
| Regenerated template and strip modules | 12 and 28 |

### Construct a packing

```sh
python -I -B scripts/templates/check.py 20 19
python -I -B scripts/templates/check.py --atlas
python -I -B scripts/scan.py
```

The first command displays a 20 × 19 board with 62 nets and eight holes. Dots are uncovered cells. Matching labels denote a single net. The second prints all initial panels with local labels and a legend. A text copy is in [reports/atlas.txt](reports/atlas.txt). The last command runs the small uncompressed check printed in the article. Its expected output is `169418 345407`.

### Read a template

The [JSON data](scripts/templates/templates.json) list the shapes in Figure 1 order, starting at zero. Each template provides a base width and height, the number of marks `g`, a Boolean `both` for two-way extension and lists for nine groups. The digits in Supplement A correspond to the following keys in row order.

```text
1 NW       2 N        3 NE
4 W        5 M        6 E
7 SW       8 S        9 SE
```

A triple `[k, x, y]` with `k < 88` starts with net `k // 8`. Bit 0 swaps the two coordinates, bit 2 negates the resulting first coordinate and bit 1 negates the resulting second coordinate. Then add `(x,y)`. Code 88 gives one mark at `(x,y)`. Finally apply the group translations in equation (1). Marks belong to the four corner groups. The group names specify how the pieces move and impose no geometric boundary between neighboring groups.

[Cube12/Stable.lean](Cube12/Stable.lean) proves the recurrence. [Cube12/Checker.lean](Cube12/Checker.lean) connects its Boolean exact-cover test to the pointwise multiplicity condition. Files `Line2` through `Line7` and `Plane8` through `Plane13` hold the individual proofs. [Cube12/Cases.lean](Cube12/Cases.lean) handles transposition, small sides and the exceptional representative pair (7,7).

### Read the strip certificate

[Strip6/Plan.lean](Strip6/Plan.lean) labels each part of the board by its least row-major index. [Strip6/Scan.lean](Strip6/Scan.lean) and [Strip6/Finish.lean](Strip6/Finish.lean) relate this description to the finite table. [Strip6/Stair.lean](Strip6/Stair.lean) supplies the matching packing.

In [Strip6/Kernel.lean](Strip6/Kernel.lean), a 37-bit record stores the set of six row residues in bits 0–5, the column in 6–8, the hole count in 9–11 and the offset mask in 12–36. The 21-bit move witness specifies a positive jump length in its low five bits and a proposed destination index in its remaining 16 bits. The checker reconstructs every legal option and validates the jump, destination, residue inclusion and exclusion of a terminal destination. The initial state is allowed as a source. No move can lead back to it.

The encoded records and proofs are in `Strip6/Records.lean`, `Section00.lean` through `Section24.lean`, and `AllRows.lean`. The finite evaluations use kernel reduction (`decide +kernel`). The formal conclusions require no trust in the generators or the external check scripts. The audited declarations depend on at most `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

OpenAI Codex was used extensively in developing and writing the proofs, the formalization, the checks and the accompanying manuscript.
