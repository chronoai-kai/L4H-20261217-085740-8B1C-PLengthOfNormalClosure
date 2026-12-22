# A cyclic normal p-subgroup containing its centralizer

Suppose $G$ has a cyclic normal $p$-subgroup $V$ with $C_G(V)\le V$. Then every Sylow $p$-subgroup of $G$ is normal. If $G$ is finite, the normal closure of every subgroup of a Sylow $p$-subgroup has $p$-length at most one in the frozen definition.

Conjugation gives an action of $G$ on $V$. Any two automorphisms of a cyclic group commute. If they send a fixed generator to its $r$th and $s$th powers, their two composites send it to its $(rs)$th and $(sr)$th powers. Thus every commutator in $G$ lies in the kernel of the action, which is $C_G(V)$. Every Sylow $p$-subgroup $P$ contains $V$, so for $x\in P$ and $g\in G$ we have $(gxg^{-1}x^{-1})x\in P$. This gives normality of $P$. The normal closure of a subgroup of $P$ then remains inside the $p$-group $P$ and has at most one counted factor.

For example, in $S_3$ at $p=3$ the normal subgroup $A_3$ is cyclic and contains its centralizer. The action by a transposition inverts its generators. The normal closure of $A_3$ is $A_3$ and has one counted factor.

A finite $p$-soluble group with $O_{p'}(G)=1$ has $C_G(O_p(G))\le O_p(G)$ by the Hall–Higman centralizer lemma. Consequently the result applies when $O_p(G)$ in the reduced group is cyclic. The separate prime-to-$p$ kernel lifting argument transfers that bound back to the original normal closure. [Centralizer lemma in the uniform problem discussion](https://github.com/lean4human/L4H-20261217-085740-8B1D-UniformPLengthOfNormalClosure/issues/2#issuecomment-7829524409) · [Kernel lifting proof](https://github.com/chronoai-kai/L4H-20261217-085740-8B1C-PLengthOfNormalClosure/tree/research/p-length-quotient-lift)

Compile the frozen `lean/targets/proposition/Target.lean` as `Target.olean` on the Lean search path. Both declarations passed Lean 4.35.0 at trust level zero with warnings treated as errors using Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The general exponent-only bound remains open. Developed in Codex with GPT-6 and shared under CC BY 4.0. [Frozen target](https://github.com/lean4human/L4H-20261217-085740-8B1C-PLengthOfNormalClosure/blob/3d68e9893c45729e1c6b0bb4d2cdf7e01235272e/lean/targets/proposition/Target.lean)

## A unique minimal normal subgroup in the quotient reduction

Lean verifies the finite-group step in the minimal counterexample argument. Suppose every quotient by a nontrivial normal subgroup satisfies the required bound, and combining two such bounds with disjoint kernels would give the bound for the original group. If the original bound fails, the group has a unique minimal nontrivial normal subgroup.

The nontrivial normal subgroups form a finite partially ordered set. If two minimal members are distinct, their intersection must be trivial by minimality. Combining their quotient bounds would then contradict failure on the original group. The theorem takes the quotient bound and its lifting property as hypotheses, so it also applies when a bound refers to the image of a marked subgroup. [Written reduction](https://github.com/lean4human/L4H-20261217-085740-8B1C-PLengthOfNormalClosure/issues/2#issuecomment-7857880734)

Lean 4.35.0 checked `MinimalNormalReduction.lean` at trust level zero with warnings treated as errors. The reduction leaves the required p-length bound open in Lean.

## Marked supports in the norm argument

The proposed bound for odd primes other than Fermat primes uses a vector with coefficients zero or one to mark a cycle of tensor factors. If a permutation gives vanishing second differences in those coefficients, the marked set is invariant. Lean verifies this pointwise over any nontrivial ring in which two is nonzero. It also verifies the separate support step used in the same argument. A nonzero coefficient whose first and second translates both vanish contradicts the second-difference equation. [AlyciaBHZ’s written argument](https://github.com/lean4human/L4H-20261217-085740-8B1C-PLengthOfNormalClosure/issues/2#issuecomment-7928318267)

Lean 4.35.0 checks the three declarations in `MarkedSupport.lean` with `--trust=0 -DwarningAsError=true` and pinned Mathlib. The norm image construction and the passage to a p-length bound remain to be formalized. Codex with GPT-6 developed this formalization under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
