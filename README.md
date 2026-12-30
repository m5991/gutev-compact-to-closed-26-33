# Extending continuous selections from compact to closed sets forces compactness

For a Hausdorff space X let C(X) and F(X) be the families of its nonempty compact and nonempty closed
subsets with the Vietoris topology. A *continuous selection* for such a family 𝒟 is a continuous map g : 𝒟
→ X with g(S) ∈ S for every S ∈ 𝒟. V. Gutev (*Extension of hyperspace selections*, arXiv:2310.19085v2,
Section 5) studies the following property of X.

* **(5.2)** C(X) has a continuous selection, and each one extends to a continuous selection for F(X).

If X is compact, then C(X) = F(X) and there is nothing to extend. Question 26 of the paper asks whether
any other space has this property. The answer is no.

**Theorem.** X has property (5.2) if and only if X is compact and C(X) has a continuous selection.

With a theorem of van Mill and Wattel (1981) this says that the spaces with property (5.2) are exactly the
compact orderable spaces. The theorem answers eight questions of Gutev's paper. We found no earlier answer
to any of them.

| Question | The paper asks | Answer | Lean |
|---|---|---|---|
| 26 | Does there exist a non-compact space with property (5.2)? | no | `question_26` |
| 27 | Is each component of a space with property (5.2) compact? | yes | `question_27` |
| 28 | Is every locally compact space with property (5.2) compact? | yes | `question_28` |
| 29 | Is every Lindelöf space with property (5.2) compact? | yes | `question_29` |
| 30 | Is every metrizable space with property (5.2) compact? | yes | `question_30` |
| 31 | Is every countably paracompact space with a clopen π-base and property (5.2) normal? | yes | `question_31` |
| 32 | Is every weakly paracompact space with a clopen π-base and property (5.2) compact? | yes | `question_32` |
| 33 | Is every totally disconnected normal (or metrizable) space with property (5.2) compact? | yes | `question_33` |

* [PROOF.md](PROOF.md): the complete proof, about three pages.
* [CompactToClosed.lean](CompactToClosed.lean): the same proof in Lean 4 with Mathlib.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem and the eight answers. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

In Lean the theorem is `selectionsExtend_compact_closed_iff`. The additional assumptions of Questions
27–33 are not needed for the proof. `question_28`, `question_29`, `question_30` and `question_33` state
them anyway. `question_31` and `question_32` leave them out, because Mathlib has no definition of
countably paracompact, of weakly paracompact and of a π-base; so they say more than what was asked.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take about one minute after the download. [check/results.txt](check/results.txt) is the output
of our run. The definitions of a selection and of F(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The other
definitions at the top of the Lean file are ours, and they are short.

## What is not ours

**The questions and the known cases.** Gutev proved that a space with property (5.2) is compact if it is
weakly orderable (his Proposition 5.3), locally connected (Corollary 5.4), locally compact and paracompact
(Corollary 5.6), separable and metrizable (Corollary 5.7), or strongly ω-collectionwise Hausdorff with a
clopen π-base (Corollary 5.9). The first proof extends the selections S ↦ min S and S ↦ max S. We extend a
similar selection, which exists without any order.

**Kings.** A king of a set S is a point m of S such that every y ∈ S satisfies y ≤ z ≤ m for some z ∈ S.
H. G. Landau (1953) showed that every finite tournament has a king. M. Nagao and D. Shakhmatov (2012)
showed that every compact space with a continuous weak selection has one. In the theory of voting the
kings of a tournament form its *uncovered set* (P. Fishburn 1977, N. Miller 1980). J. Duggan (2013) proved
semicontinuity results for several versions of the uncovered set in compact metric spaces. Gutev discusses
kings in Section 7 of his paper, without a link to property (5.2).

**Changing a selection so that it picks the last point.** For finite sets this is known in a similar form.
S. García-Ferreira, V. Gutev and T. Nogura, and then N. Jiang, used the smallest nonempty subset of S
whose points lie after all other points of S; for finite S it depends continuously on S.

**What we add.** The set K(S) of the kings of S depends continuously on the compact set S (Lemma 3). So a
space with a continuous selection for C(X) has one that picks the last point of S whenever S has a last
point. The extension of this selection to F(X) gives a limit to every ultrafilter on X.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | Questions 26–33, Propositions 5.1–5.3, Corollaries 5.4–5.9, Section 7 | the arXiv version read, the journal version not |
| M. Nagao, D. Shakhmatov, *On the existence of kings in continuous tournaments*, Topology Appl. 159 (2012), 3089–3096, arXiv:1205.0600 | Theorem 2.3: kings of compact spaces | the arXiv version read |
| J. van Mill, E. Wattel, *Selections and orderability*, Proc. Amer. Math. Soc. 83 (1981) | orderability of compact spaces with a continuous weak selection; not used in the proof | quoted from the first paper |
| N. Jiang, *On existence of continuous selection for finite sets*, RIMS Kôkyûroku 1531 (2007), 27–30 | Proposition 1.3 and Lemma 2.1: the smallest set of this kind, and its continuity for finite sets | read |
| J. Duggan, *Uncovered sets*, Soc. Choice Welf. 41 (2013), 489–535 | semicontinuity of uncovered sets (Propositions 56 and 58 in the working paper of 2011) | the working paper read, the journal version not |
| S. García-Ferreira, V. Gutev, T. Nogura, *Extensions of 2-point selections*, New Zealand J. Math. 38 (2008), 1–8 | the smallest dominating subset of a finite set | quoted from Jiang's paper |
| H. G. Landau, *On dominance relations and the structure of animal societies III*, Bull. Math. Biophys. 15 (1953), 143–148 | kings of finite tournaments | quoted from the first paper |
| P. C. Fishburn, *Condorcet social choice functions*, SIAM J. Appl. Math. 33 (1977); N. R. Miller, *A new solution set for tournaments and majority voting*, Amer. J. Polit. Sci. 24 (1980) | the uncovered set | not read, cited from general knowledge |

## How this was made

AI agents (Claude, by Anthropic) found the theorem and the proof, wrote the Lean file and wrote this text,
on 29 and 30 December 2026. Other AI agents that saw nothing but the statement and the proof searched it
for an error and found none. No human mathematician has taken part yet. Corrections and references to
earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
