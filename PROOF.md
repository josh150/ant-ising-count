# The argument, with a guide to the files

Logarithms are natural. Lean names are given at each step, and [Model.lean](Model.lean) has the definitions.

## 1. The ant on a graph

Take a finite graph with a clockwise order of the edge ends at each vertex. Every edge holds a phase 0, …, n − 1. The ant is at an edge end, that is, at a vertex and facing an edge. It reads the phase of that edge and adds one to it. On R it turns to the next edge end at the same vertex. On L it goes along the edge and turns to the next edge end after its arrival (`Board.move`).

**The move is a bijection** (`move_bijective`, [Count.lean](Count.lean)). From the state after the move, the edge end just before the ant's in clockwise order belongs to the edge just read. Its phase tells which letter was read, and so where the ant came from.

**Marks.** Mark some of the phases so that reading an L changes the mark and reading an R keeps it, also from the last phase to the first (`Fits`). With an even number of L's, marking the phases that have an odd number of L's before them does this, and so does marking the others (`parityMark_fits`, `Fits.compl`). One of the two marks fewer than half the phases, unless each marks exactly half (`exists_marks`).

**The charge** of a state is the set of vertices with an odd number of marked edge ends, with the ant's vertex switched in or out. An R changes neither the marks nor the ant's vertex. An L along the edge from u to v changes the mark of that edge, which switches u and v, and moves the ant from u to v, which switches both back. So the charge is kept (`charge_move`), and one move permutes the states of charge {O} (`steady`).

## 2. The count

Let m phases be marked, with 2m < n, and w = m/(n − m). For a set A of edges, m^|A| (n − m)^(|E|−|A|) phase fields have exactly the edges of A marked (`card_visible`). That is a constant times w^|A|.

With the ant at v, the charge is {O} exactly when the vertices of odd degree in A are O and v, or none if v = O (`charge_iff`). So the number of states with the ant at a given edge end of v is a constant times

    Z(O, v) = Σ w^|A|, over the sets A with odd degree exactly at O and v.

**The Ising side.** For spins σ = ±1, exp(K σσ′) = cosh K · (1 + σσ′ tanh K). Multiply over the edges, expand, and sum over the spins. A term survives only if every spin occurs an even number of times. This gives Σ_σ σ_O σ_v exp(K Σ σσ′) = c · Z(O, v) with w = tanh K, where c does not depend on v (`spin_sum`, `corr_num`). Hence ⟨σ_O σ_v⟩ = Z(O, v)/Z(O, O) (`corr_eq`).

Both sides are now the same sum. Dividing by the total gives `side_law`, and adding over the edge ends at v gives `room_law`.

## 3. The torus

In [Torus.lean](Torus.lean) the vertices are the squares of the ant's color and the edges are the sites. A right turn followed by a step keeps the square on the ant's right, and goes to its next corner. A left turn crosses the site to the opposite square. So the turning ant is the ant of Section 1 (`lift_move`). Its sector is the set of states of charge {O} (`lift_sector`), and the Ising model on squares is the one on this graph (`agree_eq`, `corr_board`). Every square has four corners, so all degrees are 4 and cancel. A site joins two squares and the ant can arrive at it in two ways, one for each. This gives the site part of `torus_law`.

This needs both sides to be even, so that squares and sites can be colored like a checkerboard. The arrival class says that the ant arrives vertically exactly at the even sites, and every move keeps that.

## 4. The test

Now the word is RᵃLL with a ≥ 1, and w = 1/(a + 1). Only the last phase is marked. A visible state X is the set of marks with the ant's site and heading.

**What a move does to X** ([Chain.lean](Chain.lean)). At a marked site the ant turns left and erases the mark. At an unmarked site it either turns right and leaves the marks alone, or turns left and adds a mark. Write X⁺ for the visible state after adding a mark at X.

**The forced predecessor** (`predecessor`). X⁺ can be reached only by adding a mark at X. For a steady law ν this gives

    ν(X⁺) = the mass of the states that look like X and are about to add a mark.

So the chance of adding a mark at X is ν(X⁺)/ν(X), which depends on the visible law alone. For uniform counting it is w, since one in a + 1 of the unmarked phases adds a mark (`card_adds`). This is one direction of `criterion`.

**The other direction.** If the chance is w at every unmarked X that occurs, then the visible law is steady for the random walk that adds a mark with chance w at an unmarked site (`StationaryLaw.balance`). The visible law π of uniform counting is steady for it too. Let f = ν/π. Because both laws are steady, the average squared change of f along a step of the walk, weighted by π, is zero. So f is constant along every step, and by the next paragraph on the whole sector (`unique`, [Criterion.lean](Criterion.lean)).

**The sector is connected** (`sector_connected`, [Connect.lean](Connect.lean)). Treat marks as vectors modulo two, and use steps in both directions. First allow a right turn at a marked site as well. Then a tour does not depend on the marks, and the changes of marks made by closed tours from home form a subspace. Give each square the change made by a tour to it. Modulo the subspace this label does not depend on the tour. Crossing a site goes from one of its two squares to the other and changes only that site's mark, so the mark at a site is the sum of the two labels. So a set of marks is the sum of the labels of its odd squares, and those are fixed by the sector. Last, a right turn at a marked site is not a step of the walk, but steps of the walk, some taken backward, have the same effect (`sector_rel`). Since π is positive on the sector and steady, steps forward alone also suffice (`irreducible`).

**Following the Ising map** ([Follow.lean](Follow.lean)). `sector_iff` and `sum_uniform` identify the sector and the uniform law of this section with those of Section 3. So a law that passes the test has the square probabilities of `torus_law` (`ising_of_rate`).

**One cycle.** Equal time along the cycle through any state of the sector is a steady law (`cycle_stationary`). So the test applies to a single periodic ant (`cycle_criterion`).
