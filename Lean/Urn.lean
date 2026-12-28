module
public import Quadratic
public import Mathlib.Algebra.MvPolynomial.Eval
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Urn
open Formula MvPolynomial
variable {ι : Type} [Fintype ι] [Nonempty ι]

abbrev Index (ι : Type) := ι →₀ ℕ
def size (a : Index ι) := ∑ i,a i
def mass (a : Index ι) : ℝ := Fintype.card ι + 2*(size a:ℝ)
def center (a : Index ι) (i : ι) := (2*(a i:ℝ)+1)/mass a
def bump (a : Index ι) (i : ι) := a+Finsupp.single i 1
def coeff (a : Index ι) := (∏ i,oddProduct (a i)) /
  (∏ j ∈ range (size a),((Fintype.card ι:ℝ)+2*j))
def tilt (a : Index ι) (P : Poly ι) :=
  functional (Fintype.card ι) (monomial a 1 * P) / coeff a

theorem mpos (a : Index ι) : 0 < mass a := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  unfold mass;positivity

theorem cpos (a : Index ι) : 0 < coeff a := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  unfold coeff oddProduct
  exact div_pos (prod_pos fun i _ => prod_pos fun j _ => by positivity)
    (prod_pos fun j _ => by positivity)

omit [Nonempty ι] in
theorem monMoment (a : Index ι) (c : ℝ) :
    functional (Fintype.card ι) (monomial a c) = c*coeff a := by
  change moment _ _ = _
  rw [momentExpand _ _ _ support_monomial_subset,sum_singleton,coeff_monomial,ite_eq_left rfl]
  have he : (∏ i ∈ a.support,oddProduct (a i)) = ∏ i,oddProduct (a i) :=
    a.prod_fintype (fun _ n => oddProduct n) (by simp [oddProduct])
  have hs : a.sum (fun _ n => n) = size a :=
    a.sum_fintype (fun _ n => n) (by simp)
  rw [he,hs,mul_div_assoc];rfl

omit [Nonempty ι] in
theorem bsize (a : Index ι) (i : ι) : size (bump a i) = size a + 1 := by
  simp [bump,size,Finsupp.single_apply,sum_add_distrib]

omit [Nonempty ι] in
theorem bmass (a : Index ι) (i : ι) : mass (bump a i) = mass a+2 := by
  unfold mass;rw [bsize];push_cast;ring

omit [Nonempty ι] in
theorem bcoeff (a : Index ι) (i : ι) : coeff (bump a i) = coeff a * center a i := by
  have h (j : ι) : oddProduct (bump a i j) =
      oddProduct (a j)*(if i = j then 2*(a i:ℝ)+1 else 1) := by
    by_cases hh : i = j
    · subst j;simp [bump,oddProduct,prod_range_succ]
    · simp [bump,hh]
  unfold coeff
  simp_rw [h]
  rw [bsize,prod_range_succ,prod_mul_distrib,prod_ite_eq_of_mem _ _ _ (mem_univ i)]
  unfold center mass
  rw [mul_div_mul_comm]

theorem centerSum (a : Index ι) : ∑ i,center a i = 1 := by
  unfold center
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  rw [add_comm]
  have he : ∑ i,(a i:ℝ) = size a := by simp [size]
  rw [he]
  exact mul_inv_cancel₀ (mpos a).ne'

theorem centerBounds (a : Index ι) (i) : 0 ≤ center a i ∧ center a i ≤ 1 := by
  have h (j) : 0 ≤ center a j := div_nonneg (by positivity) (mpos a).le
  exact ⟨h i,(single_le_sum (f := center a) (fun j _ => h j) (mem_univ i)).trans_eq (centerSum a)⟩

theorem tiltX (a : Index ι) (P : Poly ι) (i : ι) :
    tilt a (P*X i) = tilt (bump a i) P * center a i := by
  have he : (monomial a 1 : Poly ι) * (P * X i) = monomial (bump a i) 1 * P := by
    rw [mul_comm P,← mul_assoc]
    change monomial a (1:ℝ) * monomial (Finsupp.single i 1) 1 * P = _
    rw [monomial_mul_monomial,one_mul];rfl
  unfold tilt;rw [he,bcoeff]
  have hp : 0 < center a i := div_pos (by positivity) (mpos a)
  have hq := cpos a
  field_simp

omit [Nonempty ι] in
theorem tiltAdd (a : Index ι) (P Q : Poly ι) :
    tilt a (P+Q) = tilt a P+tilt a Q := by unfold tilt;rw [mul_add,map_add,add_div]

theorem tiltC (a : Index ι) (c : ℝ) : tilt a (C c) = c := by
  unfold tilt
  change functional _ (monomial a 1 * monomial 0 c)/_ = _
  rw [monomial_mul_monomial,add_zero,one_mul,monMoment,mul_div_cancel_right₀ _ (cpos a).ne']

theorem split (a : Index ι) (P : Poly ι) :
    ∑ i,tilt a (P*X i) = tilt a P := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    unfold tilt
    have h (i) : (monomial a 1 : Poly ι) * (monomial b c * X i) =
        monomial (bump (a+b) i) c := by
      change monomial a (1:ℝ) * (monomial b c * monomial (Finsupp.single i 1) 1) = _
      rw [← mul_assoc,monomial_mul_monomial,monomial_mul_monomial,one_mul,mul_one];rfl
    simp_rw [h,monMoment,bcoeff,div_eq_mul_inv,← sum_mul,← mul_sum,centerSum,
      monomial_mul_monomial,one_mul,monMoment,mul_one]
  | add p q hp hq => simp_rw [add_mul,tiltAdd,sum_add_distrib,hp,hq]

omit [Nonempty ι] in
theorem tiltZero (P : Poly ι) : tilt (0 : Index ι) P = moment (Fintype.card ι) P := by
  have he : coeff (0 : Index ι) = 1 := by simp [coeff,size,oddProduct]
  unfold tilt
  rw [he,div_one,show (monomial 0 1 : Poly ι) = 1 by rfl,one_mul]
  rfl

theorem centerMove (a : Index ι) (i j : ι) :
    |center (bump a i) j-center a j| ≤ 2/mass a := by
  have hp := mpos a
  have h0 := centerBounds a j
  unfold center at *
  rw [bmass]
  have hh : (2*(a j:ℝ)+1) ≤ mass a := (div_le_one hp).mp h0.2
  by_cases h : i = j
  · subst j
    simp only [bump,add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one]
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith
  · simp [bump,h]
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith

theorem descend (a : Index ι) (P : Poly ι) : ∃ i,tilt (bump a i) P ≤ tilt a P := by
  by_contra! h
  have hl : ∑ i,tilt a P*center a i < ∑ i,tilt a (P*X i) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rw [tiltX]
    exact mul_lt_mul_of_pos_right (h i) (div_pos (by positivity) (mpos a))
  rw [← mul_sum,centerSum,mul_one,split] at hl
  exact lt_irrefl _ hl

theorem far (P : Poly ι) (n : ℕ) :
    ∃ a : Index ι,n ≤ mass a ∧ tilt a P ≤ moment (Fintype.card ι) P := by
  induction n with
  | zero => exact ⟨0,by simpa using (mpos (0 : Index ι)).le,(tiltZero P).le⟩
  | succ n ih =>
    obtain ⟨a,ha,hb⟩ := ih
    obtain ⟨i,hi⟩ := descend a P
    exact ⟨bump a i,by rw [bmass,Nat.cast_succ];linarith,hi.trans hb⟩

end Urn
end
end
end Multipartite
