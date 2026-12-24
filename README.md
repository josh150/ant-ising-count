# Counting an ant's states gives the Ising model

**Project direction and maintenance: Josh Miller · Wander** | [Mathematical argument](PROOF.md) | [Lean statements](Challenge.lean) | [Verification](#verification)

Take a generalized Langton ant such as RRRLL on a torus with even sides. List every state (all the site colors, with the ant's place and heading) that shares the conserved parity of the blank start, and count them all equally. Where is the ant? This project proves in Lean 4 that **the answer is exactly an Ising correlation**. Sites are the points the ant stands on, and four neighboring sites are the corners of a unit square. The ant's square is the one behind it on its right as it arrives at a site. The chance that the ant's square is a given square is proportional to the correlation of two Ising spins, one on that square and one on the start square.

**The count is not new.** [slow-ants](https://github.com/rayhandestian/slow-ants/tree/362ea7e0e731ffb04584599e8aca2f2d5facdd85) by rayhandestian published it on 15 November 2026 with a written proof, for finite graphs. This is a Lean proof of it. The project adds an exact test for when an ant's long-run behavior agrees with the count.

**This is about all states together, not about one ant.** It does not say what the ant does from a blank grid. On the 4 × 4 torus the blank RRRLL ant's square is its start square 31.9% of the time, and the count gives 28.1%. On the infinite grid, whether the blank RRRLL ant settles to the Ising values is open.

## A small example

On the 2 × 2 torus, RRRLL has 2500 states in the blank start's sector, defined below. In 1412 of them the ant's square is its start square, so the chance is 1412/2500 = 353/625. There are only two squares of the ant's color, and they meet at all four sites. For two Ising spins joined by four bonds with tanh K = 1/4, the correlation is tanh 4K = 272/353. The formula gives 1/(1 + 272/353) = 353/625, the same number. [Examples.lean](Examples.lean) checks the two counts in Lean.

## The setting

A rule is a cyclic word in R and L. Each site holds a phase, its place in the word. In one move the ant reads the phase of its site, advances it by one, turns as the letter says and steps forward. Mark a phase if an odd number of L's come before it in the word. If more than half the phases are then marked, mark the others instead. Write m for the number of marked phases out of n, and set

    tanh K = m/(n − m).

For RᵃLL only the last phase is marked, so tanh K = 1/(a + 1). RRRLL has tanh K = 1/4.

The ant's **square** is the unit square, with four sites as its corners, behind the ant on its right as it arrives at a site. A right turn keeps it and a left turn moves to the diagonally opposite square, so the ant uses the squares of one checkerboard color. If the word has an even number of L's, the squares with an odd number of marked corners, with the ant's own square switched in or out, never change. From a blank start that set is just the start square O. The ant always arrives heading north or south at the sites with x + y even, and east or west at the others, as from the blank start. The states with this parity and this arrival rule are the **sector**. The Ising spins live on the squares of the ant's color, with a bond at each site where two of them meet.

The count itself works on any finite graph. There the ant stands at a vertex facing an edge, the phases sit on the edges, R turns to the next edge at the same vertex, and L goes along the edge first. The torus is the case where the vertices are squares and the edges are sites.

All definitions are in [Model.lean](Model.lean), which calls a graph a *board*, its vertices *rooms* and its edges *doors*.

## What is proved

**On any finite graph**, with ⟨σ_O σ_v⟩ the Ising correlation and all states of parity {O} counted equally:

| Lean, in `AntIsing` | Statement |
|---|---|
| `room_law` | The ant is at vertex v with probability deg(v)⟨σ_O σ_v⟩ / Σ_u deg(u)⟨σ_O σ_u⟩. |
| `side_law` | All edge ends at v are equally likely. Each has probability ⟨σ_O σ_v⟩ / Σ_u deg(u)⟨σ_O σ_u⟩. |
| `steady` | One move permutes these states, so equal counting is a steady law. |
| `exists_marks` | A word with an even number of L's has such marks, unless exactly half its phases would be marked. |
| `charge_flat`, `exists_state` | A blank start with phase 0 unmarked has parity {O}, where O is the ant's vertex. If O has an edge, some state has parity {O}. |

**On every torus with both sides even:**

| Lean, in `AntIsing.Torus` | Statement |
|---|---|
| `torus_law` | For every word with an even number of L's and 2m < n: equal counting is steady, the ant's square is h with probability G(h)/ΣG, and the ant is at the site joining squares h and j with probability (G(h) + G(j))/(4ΣG). Here G(h) = ⟨σ_O σ_h⟩. |
| `rrrll_square_law` | RRRLL, with K = ½ log(5/3). |
| `blank_sector` | The blank start is in the sector of its own square, if phase 0 is unmarked. |

**When does an ant agree with the count?** Take RᵃLL with a ≥ 1. What is *visible* is which sites are marked, and the ant's site and heading. Take any steady law on the sector, such as equal time along one cycle.

| Lean, in `AntIsing.Sampling` | Statement |
|---|---|
| `criterion` | The law shows the same visible picture as uniform counting **if and only if**, in every visible situation that occurs with the ant at an unmarked site, the next move adds a mark with chance exactly 1/(a + 1). |
| `ising_of_rate` | So an ant that passes this test is at each square with exactly the Ising probability. |
| `cycle_criterion` | The test for the time averages along a single cycle. |
| `uniform_stationary`, `uniform_weight` | Uniform counting is steady, and it gives a visible state with k marks a weight proportional to (1/(a + 1))ᵏ. |
| `irreducible` | The matching random walk, which adds a mark with chance 1/(a + 1), can go from any visible state of the sector to any other. |

The chance must be right in every visible situation separately. The right average over all situations is not enough.

### What is not proved

- That any particular ant passes the test. The blank RRRLL ant on the 4 × 4 torus fails it, and so does every single cycle on the 2 × 2 torus for RRRLL and on the 2 × 4 torus for RLL ([scripts/sampling.py](scripts/sampling.py)). Uniform counting passes.
- Anything about the infinite grid, or limits as the torus grows.
- Words with an odd number of L's, or with exactly half the phases marked. For the first, the parity is not kept. In the second case tanh K would be 1.

### Reading the Lean

- A graph may have double edges and edges from a vertex to itself, and need not be connected. The clockwise order may be any permutation of the edge ends that keeps each at its vertex.
- m = 0 is allowed, with K = 0. In `room_law` and `side_law`, if O has no edge then no state has parity {O}, and Lean reads both sides, which are 0/0, as 0.
- `side_law` and `room_law` hold for any marks with 2m < n. Only `steady` needs the marks to fit the word.
- On a torus with a side of length 2, two squares can meet at more than one site. Each such site counts as a bond.
- `criterion` assumes the law is steady on full states, phases included.

## Why it is true

1. **Counting phases.** A marked site can hold any of m phases and an unmarked one any of n − m. So a set of marks has weight proportional to (m/(n − m)) to the number of marked sites.
2. **Parity.** The sector fixes which squares have an odd number of marked corners: O and the ant's square, or none if they are the same.
3. **The Ising expansion.** The classical high-temperature expansion writes ⟨σ_O σ_h⟩ as a sum over sets of bonds with odd degree exactly at O and h, each weighted by tanh K to the number of bonds. That is the same sum.
4. **The test.** A visible state just after a mark is added has only one possible predecessor. So the chance of adding a mark there is fixed by the visible law. If the chance is always 1/(a + 1), the visible law is steady for the matching random walk, which has only one steady law on the sector.

[PROOF.md](PROOF.md) has the argument with a guide to the files.

## Prior work

**slow-ants had the count first.** In [docs/derivation.md](https://github.com/rayhandestian/slow-ants/blob/362ea7e0e731ffb04584599e8aca2f2d5facdd85/docs/derivation.md), under "One parity", steps 1 to 3 prove that the move is a permutation, that the parity is kept, and that counting gives the Ising correlation, on any finite graph without edges from a vertex to itself. It also describes the grid ant as this walk, with every other corner as a vertex and each cell as an edge, which is the picture used for the torus here. It notes that a single ant need not follow the count on a small graph, with an example on a 4-cycle. Step 4 has the random walk used here, with a general pair of chances, and shows that the count is steady for it. It checked by computer on nine small graphs that this walk reaches every allowed state. The project also states the conjecture that such ants settle to the Ising values from a blank grid, for a wider family than RRRLL. It says that Claude wrote the text and that no person checked the mathematics. It has no Lean. Our first note on the count, which is not in this repository, is dated 15 December 2026. No slow-ants code or text is used here.

**The conserved parity** is the left-turn form of the face charge in [Hao Ke's Theorem 6.1](https://doi.org/10.5281/zenodo.23844710), in the paragraph after equation (17). A related parity is in Section 4 of [Gale, Propp, Sutherland and Troubetzkoy](https://arxiv.org/abs/math/9501233).

**The Ising expansion** is classical and usually credited to van der Waerden. [Grimmett and Janson](https://doi.org/10.37236/135), Theorem 1.7, state the version used here. A Lean proof for simple graphs was already public in [phasetr's ising-model](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Conditioning/CorrelationClosed/ClosedForm.lean#L202) (August 2026). The proof here is separate, and allows double edges and edges from a vertex to itself.

**The random walk** is close to the [worm algorithm](https://arxiv.org/abs/cond-mat/0103146) of Prokof'ev and Svistunov, which samples the same sets of bonds with random steps. slow-ants points this out.

**Matching a walk that has no randomness to a random one** is the subject of work on rotor walks. [Holroyd and Propp](https://arxiv.org/abs/0904.4507) show that on a finite chain a rotor walk visits states with the frequencies of the random walk. There each state has a counter of its own. An ant has one counter per site for all the visible situations at that site, so the theorem does not apply.

We searched the web and GitHub through 24 December 2026 and found no earlier statement of the test in `criterion`. The search was not exhaustive. Comparing a steady law with a chain's only steady law is a standard argument, and no claim of priority is made.

## Verification

With [Lean 4.37.0](lean-toolchain) and Lake, run from the repository root:

```sh
lake exe cache get
sh replay.sh
```

The [replay](replay.sh) builds everything, prints the axioms of the fifteen theorems, checks every proof file with `leanchecker`, and compares the Lean definitions with two separate Python models. The models also test the laws in exact fractions on small graphs and tori. The theorems use only `propext`, `Classical.choice` and `Quot.sound`. Only [Challenge.lean](Challenge.lean) contains `sorry`: it states the fifteen theorems without proof, for comparison with [Solution.lean](Solution.lean). [verification](verification/README.md) says what was run on which files, with logs, and what has not been done.

The files in [.github/workflows](.github/workflows), [scripts/metadata.sh](scripts/metadata.sh) and [scripts/check-challenge.sh](scripts/check-challenge.sh) are for checks by the [Palomar registry](https://palomar-registry.org). They are not part of the proof.

## Credit

Josh Miller created Wander, directed this work and is responsible for it. AI systems wrote the mathematics, the Lean and the text. Codex proposed the Ising correspondence within Wander and gave the first proof of the test. Claude (Anthropic) derived the count again separately and wrote the Lean and this package. No person has independently reviewed the mathematics.

The project's own materials are under the [MIT License](LICENSE). See [NOTICE](NOTICE) for its scope.
