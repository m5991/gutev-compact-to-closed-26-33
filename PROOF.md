# Extending continuous selections from compact to closed sets forces compactness

## 1. Statements

All spaces are Hausdorff and nonempty. For a space X let **C(X)** and **F(X)** be the families of its
nonempty compact and nonempty closed subsets, with the Vietoris topology. Its subbasic open sets are

{S : S ⊂ N} and {S : S meets N}, where N is open in X.

A *continuous selection* for a family 𝒟 of sets is a continuous map g : 𝒟 → X with g(S) ∈ S for every S ∈
𝒟. A *weak selection* is a selection for the sets with one or two points. V. Gutev, *Extension of
hyperspace selections*, arXiv:2310.19085v2, studies the following property of X; we call this paper [G].

* **(5.2)** C(X) has a continuous selection, and each one extends to a continuous selection for F(X).

If X is compact, then C(X) = F(X), and there is nothing to extend. Question 26 of [G] asks whether there
is any other space with property (5.2). There is none.

**Theorem.** X has property (5.2) if and only if X is compact and C(X) has a continuous selection.

By a theorem of J. van Mill and E. Wattel (1981) a compact space with a continuous weak selection is
orderable, and in a compact orderable space S ↦ min S is a continuous selection for C(X). So the spaces
with property (5.2) are exactly the compact orderable spaces. We do not use this theorem.

**Corollary.** No non-compact space has property (5.2) (Question 26). So the answers to Questions 27–33 of
[G] are positive: if X has property (5.2), then the components of X are compact (Q27); X is compact if it
is locally compact (Q28), Lindelöf (Q29), metrizable (Q30), weakly paracompact with a clopen π-base (Q32),
or totally disconnected and normal (Q33); X is normal if it is countably paracompact with a clopen π-base
(Q31). The additional assumptions are not needed.

## 2. The idea

Let h be a continuous selection for C(X). For different points x, y write x < y if h({x, y}) = x. This
relation may have cycles x < y < z < x. If it has none, then it is a linear order, and Gutev shows that X
is compact by extending the selections S ↦ min S and S ↦ max S (Proposition 5.3 of [G]). In general a
compact set S has no last point. We replace the last point by the set K(S) of the *kings* of S: the points
m of S such that every y ∈ S satisfies y ≤ z ≤ m for some z ∈ S. This notion is due to H. G. Landau (1953)
for finite tournaments, and M. Nagao and D. Shakhmatov (2012) proved that K(S) is not empty if S is
compact. We show that K(S) is compact and depends continuously on S. If m is the last point of S, then
K(S) = {m}. So S ↦ h(K(S)) is a continuous selection for C(X) that picks the last point of every set that
has one. The extension of this selection to F(X) gives a limit to every ultrafilter on X.

## 3. The kings of a compact set

In this section < is an *open tournament* on X: a relation such that for x ≠ y exactly one of x < y and y
< x holds, x < x never holds, and {(x, y) : x < y} is open in X × X. We write x ≤ y if x < y or x = y. The
complement of {y : z ≤ y} is the open set {y : y < z}. So {y : z ≤ y} is closed for every z.

Let S ⊂ X be compact and nonempty, and let x, y ∈ S. We say that *y covers x in S* if

(1) for every z ∈ S: x < z or z < y.

So x is a king of S if and only if no y ∈ S covers x in S. Let **K(S)** be the set of the kings of S. Put
x ⊑ y if

(2) for every z ∈ S: z ≤ x implies z ≤ y.

**Lemma 1.** The relation ⊑ is a partial order on S. For x, y ∈ S, y covers x in S if and only if x ⊑ y
and x ≠ y. So K(S) is the set of maximal elements of (S, ⊑). For every x ∈ S there is m ∈ K(S) with x ⊑ m.
In particular K(S) is not empty.

*Proof.* Clearly ⊑ is reflexive and transitive. If x ⊑ y, then z = x in (2) gives x ≤ y. So x ⊑ y and y ⊑
x imply x = y. If (1) holds, then z = x gives x < y, so x ≠ y; and if z ≤ x, then x < z is false, so z <
y. Hence x ⊑ y. Conversely let x ⊑ y and x ≠ y. Let z ∈ S and suppose that x < z is false. Then z ≤ x, so
z ≤ y. If z = y, then y ≤ x and, as x ⊑ y, also x ≤ y; so x = y, which is false. So z < y. This proves
(1).

For the last statement we apply Zorn's lemma to {y ∈ S : x ⊑ y}. Let D be a nonempty chain in this set.
For d ∈ D the set K_d = {y ∈ S : d ⊑ y} is the intersection of the closed sets {y ∈ S : z ≤ y} with z ∈ S,
z ≤ d. So K_d is compact, and it contains d. If d ⊑ d′, then K_{d′} ⊂ K_d. So the nonempty compact sets
K_d (d ∈ D) form a chain, and they have a common point y. This y is an upper bound of D, and x ⊑ y. So
there is a maximal element m of {y ∈ S : x ⊑ y}. It is also maximal in S, because m ⊑ m′ implies x ⊑ m′. ∎

**Lemma 2.** Suppose that y covers x in S. Then there are open sets A ∋ x, B ∋ y and N ⊃ S such that for
every compact set T ⊂ N, every a ∈ T ∩ A and every b ∈ T ∩ B: b covers a in T.

*Proof.* The set {(a, b, z) : a < z or z < b} is open in X³ and contains {x} × {y} × S. Since S is
compact, it contains A × B × N for some open sets A ∋ x, B ∋ y and N ⊃ S. ∎

**Lemma 3.** The set K(S) is compact, and K : C(X) → C(X) is continuous.

*Proof.* If x ∈ S \ K(S), then Lemma 2 with T = S gives a neighbourhood A of x with A ∩ K(S) = ∅. So K(S)
is closed in S, hence compact. Let N be open. "For all T near S" means: for all compact sets T in some
neighbourhood of S in C(X).

*Let K(S) ⊂ N. We show that K(T) ⊂ N for all T near S.* Every x ∈ S \ N is covered in S by some y ∈ S.
Take A, B, N′ as in Lemma 2. Finitely many of the sets A, say A₁, …, A_k, cover the compact set S \ N; let
B_i and N′_i be the corresponding sets. If T is near S, then T ⊂ N ∪ A₁ ∪ … ∪ A_k, T ⊂ N′_i and T meets
B_i for every i. A point a ∈ T \ N lies in some A_i, and T has a point b in B_i. By Lemma 2, b covers a in
T, so a ∉ K(T).

*Let K(S) meet N. We show that K(T) meets N for all T near S.* Let x ∈ K(S) ∩ N. For every y ∈ S \ N we
have y ≠ x, so x ⊑ y is false by Lemma 1. So there is z ∈ S with z ≤ x and y < z. If z = x, then y < x,
and there are open sets O ∋ y and G ∋ x with b < a for all b ∈ O and a ∈ G. If z ≠ x, then z < x and y <
z, and there are open sets O ∋ y, G ∋ x and P ∋ z with c < a and b < c for all b ∈ O, a ∈ G and c ∈ P. In
the first case let P = X. In both cases the following holds:

(3) if T is compact, meets P, and a ∈ T ∩ G, b ∈ T ∩ O, then a ⊑ b in T is false.

Indeed, in the first case a ⊑ b would give a ≤ b, but b < a. In the second case take c ∈ T ∩ P; then c ≤
a, and a ⊑ b would give c ≤ b, but b < c. Finitely many of the sets O, say O₁, …, O_k, cover S \ N. Let
G_i and P_i be the corresponding sets and put G = G₁ ∩ … ∩ G_k, a neighbourhood of x. If T is near S, then
T ⊂ N ∪ O₁ ∪ … ∪ O_k, T meets every P_i, and T has a point a in G. By Lemma 1 there is m ∈ K(T) with a ⊑ m
in T. By (3), m lies in no O_i. So m ∈ N. ∎

**Lemma 4.** If m ∈ S and s < m for every s ∈ S \ {m}, then K(S) = {m}.

*Proof.* We have z ≤ m for every z ∈ S. So x ⊑ m for every x ∈ S, and m is the only maximal element. ∎

## 4. Proof of the theorem

If X is compact, then C(X) = F(X), and every selection for C(X) is its own extension.

Let X have property (5.2), and let h be a continuous selection for C(X). For x ≠ y put x < y if h({x, y})
= x. This is an open tournament: h({x, y}) is x or y, the map (x, y) ↦ h({x, y}) is continuous, X is
Hausdorff, and x < y holds if and only if x ≠ y and h({x, y}) ≠ y.

Let 𝒰 be an ultrafilter on X. We show that it converges. Let L be the set of all x ∈ X with {y : x ≤ y} ∈
𝒰. If x ∉ L, then the complement {y : y < x} belongs to 𝒰. So X \ L is contained in the set L′ that we get
if we replace < by the reversed relation. Hence L ∈ 𝒰 or L′ ∈ 𝒰. The reversed relation is an open
tournament too, and in the rest of the proof we use only this property of <, not the way in which it comes
from h. So we may assume that L ∈ 𝒰.

By Lemmas 1 and 3 the map g(S) = h(K(S)) is a continuous selection for C(X). By Lemma 4,

(4) g(S) = m if m ∈ S and s < m for every s ∈ S \ {m}.

By (5.2) there is a continuous selection f for F(X) that extends g. Let T be the closure of L. It is a
nonempty closed set. We show that 𝒰 converges to p = f(T).

Let O be an open neighbourhood of p. By the continuity of f at T there are open sets N, N₁, …, N_k such
that T ⊂ N, T meets every N_i, and f(S) ∈ O for every closed set S ⊂ N that meets every N_i. Since L is
dense in T, it has a point x_i in every N_i. Put E = {x₁, …, x_k}. Then f(S) ∈ O for every nonempty closed
set S with E ⊂ S ⊂ T. The set

A = {y ∈ L : x_i ≤ y for i = 1, …, k}

belongs to 𝒰, because it is an intersection of finitely many members of 𝒰. Let y ∈ A. The finite set S = E
∪ {y} satisfies E ⊂ S ⊂ T, and s < y for every s ∈ S \ {y}. So y = g(S) = f(S) ∈ O by (4). Hence A ⊂ O,
and O ∈ 𝒰.

So every ultrafilter on X converges, and X is compact. ∎

*Proof of the corollary.* A compact Hausdorff space is normal, and its components are closed, hence
compact. ∎
