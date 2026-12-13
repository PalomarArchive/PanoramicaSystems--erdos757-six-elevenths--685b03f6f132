# A six-elevenths bound for Erdős problem 757

Suppose every four points of a finite set of real numbers determine at least five different positive distances. How many points can we keep if we want every unordered pair sum to be unique, including doubles? Such a subset is called a Sidon set.

For a **nonempty** input of size N, at least **⌈(6N + 4)/11⌉** points can be kept. For example, 1,000 eligible points always contain a Sidon subset with at least 546 points. The universal density is at least **6/11**. This is a partial answer to [Erdős problem 757](https://www.erdosproblems.com/757). The exact optimum remains open here.

## How the proof works

An equality of two different pair sums on four distinct points would force two equalities of distances. That would violate the five-distance condition. The remaining obstruction to being Sidon is a three-term arithmetic progression, where the two outer points sum to twice the middle point.

Make each such progression an edge on three vertices. Deleting a minimum set of vertices meeting every edge leaves a largest Sidon subset. Write τ for the number deleted, n for the number of vertices in an edge, and m for the number of edges. The progression system is linear, avoids a particular five-edge configuration on seven vertices, and is sparse in the sense that every k ≥ 2 vertices span at most k − 2 edges. The challenge gives the exact forbidden configuration in E757.F7Free. Extra edges on the seven vertices are allowed when detecting it.

The main step proves [Turcotte’s I11](https://github.com/hturcotte1/Erdos-757/blob/main/kb/notes/i11_conjecture.md) on that entire class, with **11τ ≤ 3n + 2m**. The proof uses a stronger auxiliary inequality for connected systems of maximum degree three without a cut vertex that are not cubic. The file [Formal757.lean](Formal757.lean) assembles the cases eliminating a minimal counterexample. The earlier reduction in [SparseReduction.lean](SparseReduction.lean) leads back to the sparse class. Lean uses an infinite ambient type for fresh labels. The family of edges is finite, and natural numbers suffice to label any finite system.

If there are c nonempty components and I isolated points, summing sparsity over components gives m ≤ n − 2c. Hence 11τ ≤ 5n − 4c. With N = n + I, the number kept satisfies 11(N − τ) ≥ 6N + 4c + 5I. The correction is at least four for a nonempty input. The empty input satisfies the proportional claim directly.

## What to check

[Challenge.lean](Challenge.lean) imports only Mathlib. It spells out the predicates and has four deliberate proof holes. The proof module [Formal757.lean](Formal757.lean) and its imports are independent of Challenge. [comparator.json](comparator.json) selects the following declarations in namespace PA757.

| Declaration | Claim |
| --- | --- |
| six_elevenths_le_sSup | The supremum of admissible densities is at least 6/11. |
| six_elevenths_admissible | The value 6/11 works for every eligible finite set. |
| sidon_nonempty | The ceiling bound holds for every nonempty input. |
| sparse_inequality | I11 holds on the full sparse class above. |

The more precise component and isolate estimate is PA757.sidon_bound. In the arithmetic definitions the difference set counts both signs and zero. Its cardinality is at least eleven exactly when there are at least five positive distances.

The upstream file named Solution.lean belongs to the earlier 8/15 project. The solution entry point for this development is **Formal757**, as specified in the configuration. All 131 files in its local import closure retain the bytes of the research version. Some headers describe the private development stage. Six modules devoted to a separate finite example are omitted.

## Reproduction

Use the pinned Lean 4.37.0-rc2 toolchain and the committed Lake manifest. From the project root run

    lake exe cache get
    lake build Challenge Formal757

The four expected challenge warnings mark the statements to be proved. To compare the two modules, use a clean checkout on a Linux host with working Bubblewrap and the supported Lean toolchain, as described in the [Palomar instructions](https://palomar-registry.org/how-to-submit).

    lake comparator --config comparator.json --json

The allowed axioms are propext, Classical.choice and Quot.sound. A successful local build alone does not constitute a registry verdict.

## Attribution and scope of review

Andre N. directed the Pan Arabica Systems project and supplied the brief, reduction and test cases. Codex developed the proof and Lean formalization. Pan Arabica Systems credits its AI research assistant as Ada Folio. [Erdős Problem a Day](https://erdosproblemaday.com/submission/zhd7uf) reports an independent AI-led rebuild and kernel check of the original submission. Human peer review is separate.

Henry Turcotte proposed I11 for progression systems. His project and [Open Problems Lab](https://github.com/kyleglsn22-spec/open-problems-lab/blob/5a622e36/ledger/erdos-757.md) investigated the broader sparse class and its implication for the density. We build on the [Ma–Tang reduction](https://arxiv.org/abs/2602.23282) and [Amin Ouahchi’s work](https://github.com/aminouahchiao-lab/erdos757-eight-fifteenths/tree/c7e4f6785ac09c1636f9aaa63546f5990e16d8a7). See [NOTICE](NOTICE) for upstream code credits.

On 12 December 2026 the project curated by Cinna Davis and GPT Astra posted a [parallel I11 argument](https://github.com/1337isnot1337/solved-conjectures/blob/3c65793208262e7458b714107e8a3adf0dbf9441/research/erdos-757-stability/THIRTY-THREE.md) and a [stronger 29/53 draft](https://github.com/1337isnot1337/solved-conjectures/blob/8eb7d364feb926bfbc95b85fd6283e6a57c887d5/research/erdos-757-stability/FIFTY-THREE.md). Neither argument enters this proof. We make no claim to exclusive priority. Further sources, automation details and statement correspondences are in [formalization.yaml](formalization.yaml).
