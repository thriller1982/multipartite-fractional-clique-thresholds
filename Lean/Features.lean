module
public import SphereMoments
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Sym.Card
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
namespace Ball
open MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace InnerProductSpace
variable {ι : Type} [Fintype ι]

open MvPolynomial

def features (ι : Type) [Fintype ι] (d : ℕ) : Finset (ι →₀ ℕ) :=
  univ.image (fun a : Sym (Option ι) d =>
    Finsupp.equivFunOnFinite.symm fun i => ((Sym.equivNatSumOfFintype (Option ι) d) a).val (some i))

theorem featureCount (d : ℕ) :
    (features ι d).card ≤ (d + Fintype.card ι).choose (Fintype.card ι) := by
  unfold features
  refine card_image_le.trans ?_
  rw [card_univ,Sym.card_sym_eq_choose,Fintype.card_option,
    show Fintype.card ι+1+d-1=d+Fintype.card ι by omega,
    ← Nat.choose_symm (show d ≤ d+Fintype.card ι by omega),Nat.add_sub_cancel_left]

theorem contained (P : Poly ι) (d : ℕ) (hd : P.totalDegree ≤ d) :
    P.support ⊆ features ι d := by
  intro a ha
  have he : ∑ i,a i ≤ d := by
    have h := (le_totalDegree ha).trans hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at h
  let b : Option ι → ℕ := fun j => Option.elim j (d - ∑ i,a i) a
  have hb : ∑ j,b j = d := by rw [Fintype.sum_option];exact Nat.sub_add_cancel he
  refine mem_image.mpr ⟨(Sym.equivNatSumOfFintype (Option ι) d).symm ⟨b,hb⟩,mem_univ _,?_⟩
  rw [Equiv.apply_symm_apply]
  exact Finsupp.ext fun _ => rfl

theorem featureExpansion (P : Poly ι) (d : ℕ) (hd : P.totalDegree ≤ d)
    (x : UnitS ι) :
    eval (fun i => x.val i) P = ∑ a ∈ features ι d,P.coeff a * monValue a x := by
  rw [← sum_subset (contained P d hd) (by
    intro a _ ha
    simp [notMem_support_iff.mp ha])]
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

end Ball

end Formula
end
end
end Multipartite
