module
public import Gram
public import Dimension
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial Matrix
variable {ι : Type}

theorem momentExpand (b : ℕ) (P : Poly ι) (s : Finset (ι →₀ ℕ)) (h : P.support ⊆ s) :
    moment b P = ∑ a ∈ s, P.coeff a *
    (∏ i ∈ a.support,oddProduct (a i)) /
    (∏ j ∈ range (a.sum fun _ e => e),((b:ℝ)+2*j)) := by
  apply sum_subset h
  intro a _ hn
  have hz := not_ne_iff.mp (mt mem_support_iff.mpr hn)
  simp [hz]

def functional (b : ℕ) : Poly ι →ₗ[ℝ] ℝ where
  toFun := moment b
  map_add' P Q := by
    rw [momentExpand b (P+Q) _ support_add,momentExpand b P _ (subset_union_left (s₂ := Q.support)),
      momentExpand b Q _ (subset_union_right (s₁ := P.support)),← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    simp [add_mul,add_div]
  map_smul' a P := by
    change moment b (a • P) = a * moment b P
    rw [momentExpand b (a • P) _ support_smul]
    unfold moment
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp [mul_assoc,mul_div_assoc]

def testPoly (F : Word r n → Poly ι) (x : Mon r n → ℝ) :=
  ∑ a, x a • mon F a

theorem quadratic (b : ℕ) (F : Word r n → Poly ι) (x : Mon r n → ℝ) :
    x ⬝ᵥ (fun a c => moment b (mon F a * mon F c) : Matrix (Mon r n) (Mon r n) ℝ) *ᵥ x =
      moment b ((testPoly F x)^2) := by
  let M : Poly ι →ₗ[ℝ] ℝ := functional b
  change _ = M _
  unfold testPoly
  rw [sq,sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,map_smul,smul_eq_mul]
  congr 1
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  rfl

def Comparisons : Prop := ∀ r n : ℕ, 3 ≤ r → r ≤ n → ∀ t : ℝ,0 ≤ t → t < 1 →
  let g := fun x : Mon r n → ℝ => moment (R r n) ((testPoly (affine t) x)^2)
  let h := fun x : Mon r n → ℝ => moment (N r n) ((testPoly flatten x)^2)
  (∀ x,x ≠ 0 → 0 < g x) ∧ (∀ x, 0 ≤ h x) ∧
  (W r n ≤ t → ∀ x, h x ≤ Q r n * g x) ∧
  (t ≤ W r n-1/(n:ℝ) → ∃ x, x ≠ 0 ∧ g x ≤ 1 ∧
    (1+1/(4*(N r n:ℝ)^2))^(2*k r n) ≤ h x * (L (N r n):ℝ))

theorem traceOfComparisons (hp : Comparisons) : TraceBounds := by
  intro r n hr hn t ht ht'
  obtain ⟨hg,hh,hl,hu⟩ := hp r n hr hn t ht ht'
  have gs : (G r n t)ᵀ = G r n t := by
    ext a c
    exact gramSymm _ _ c a
  have gp : Gram.strict (G r n t) := by
    intro x hx
    unfold G;rw [quadratic];exact hg x hx
  have hp' : Gram.positive (H r n) := by
    intro x
    unfold H;rw [quadratic];exact hh x
  have tp := Gram.tracePositive (by rw [transpose_nonsing_inv,gs] :
    (G r n t)⁻¹ᵀ = (G r n t)⁻¹) (Gram.inversePositive gp) hp'
  refine ⟨tp,?_,?_⟩
  · intro h
    rw [sq]
    refine le_trans (Gram.traceUpper gs gp (B := H r n) (q := Q r n) ?_)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast monomialCount hr hn) (by positivity))
    intro x
    unfold H G
    rw [quadratic,quadratic]
    exact hl h x
  · intro h
    obtain ⟨x,hx,h1,h2⟩ := hu h
    have h3 := Gram.traceLower gs gp hp' hx
    unfold H G at h3
    rw [quadratic,quadratic] at h3
    exact h2.trans (mul_le_mul_of_nonneg_right
      (h3.trans (mul_le_of_le_one_right tp h1)) (by positivity))

end Formula
end
end
end Multipartite
