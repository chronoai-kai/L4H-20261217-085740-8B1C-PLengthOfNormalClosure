import Target
import Mathlib.Order.Minimal
import Mathlib.Data.Set.Finite.Basic

namespace FixedPrimePLength

open Subgroup

/-- The nontrivial normal subgroups of the ambient group, with the subgroup order. -/
def nontrivialNormal {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥

/-- A property that fails on the original group but holds on all its proper quotients forces
a unique minimal nontrivial normal subgroup when the property lifts from two quotients
with disjoint kernels. The quotient property can retain a bound or any marked data. -/
theorem unique_minimal_normal_of_quotient_reduction {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (goodAmbient : Prop) (goodQuotient : Subgroup G → Prop)
    (bad : ¬goodAmbient)
    (smaller : ∀ M, nontrivialNormal M → goodQuotient M)
    (lift : ∀ M N, nontrivialNormal M → nontrivialNormal N → M ⊓ N = ⊥ →
      goodQuotient M → goodQuotient N → goodAmbient) :
    ∃! M : Subgroup G, Minimal nontrivialNormal M := by
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun M : Subgroup G => (M : Set G)) SetLike.coe_injective
  let : WellFoundedLT (Subgroup G) := Finite.to_wellFoundedLT
  have nonempty : ∃ M : Subgroup G, nontrivialNormal M :=
    ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨M, minimal⟩ := exists_minimal_of_wellFoundedLT nontrivialNormal nonempty
  refine ⟨M, minimal, ?_⟩
  intro N other
  by_contra different
  let : M.Normal := minimal.prop.1
  let : N.Normal := other.prop.1
  have disjoint : M ⊓ N = ⊥ := by
    by_contra overlap
    have common : nontrivialNormal (M ⊓ N) := ⟨inferInstance, overlap⟩
    have left : M ≤ M ⊓ N := minimal.le_of_le common inf_le_left
    have right : N ≤ M ⊓ N := other.le_of_le common inf_le_right
    exact different (le_antisymm (right.trans inf_le_left) (left.trans inf_le_right))
  exact bad (lift M N minimal.prop other.prop disjoint
    (smaller M minimal.prop) (smaller N other.prop))

end FixedPrimePLength

#print axioms FixedPrimePLength.unique_minimal_normal_of_quotient_reduction
