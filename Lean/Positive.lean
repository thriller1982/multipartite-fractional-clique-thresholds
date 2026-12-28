module
public import Urn
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Urn
open Formula MvPolynomial
variable {ι : Type} [Fintype ι] [Nonempty ι]

def Bounds (P : Poly ι) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ a : Index ι,|eval (center a) P| ≤ c ∧
    (∀ i, |eval (center (bump a i)) P-eval (center a) P| ≤ c/mass a) ∧
    |tilt a P-eval (center a) P| ≤ c/mass a

theorem bounds (P : Poly ι) : ∃ c,Bounds P c := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    refine ⟨|x|,abs_nonneg _,fun a => ?_⟩
    have hp := div_nonneg (abs_nonneg x) (mpos a).le
    simp [eval_C,tiltC,hp]
  | add P Q hp hq =>
    obtain ⟨c,hc,h1⟩ := hp
    obtain ⟨d,hd,h2⟩ := hq
    refine ⟨c+d,add_nonneg hc hd,fun a => ?_⟩
    simp only [map_add,tiltAdd,add_div]
    refine ⟨(abs_add_le _ _).trans (add_le_add (h1 a).1 (h2 a).1),?_,?_⟩
    · intro i
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add ((h1 a).2.1 i) ((h2 a).2.1 i))
    · rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (h1 a).2.2 (h2 a).2.2)
  | mul_X P j hp =>
    obtain ⟨c,hc,h⟩ := hp
    refine ⟨3*c,by positivity,fun a => ?_⟩
    obtain ⟨h1,h2,h3⟩ := h a
    have hl := mpos a
    have hm (b : Index ι) (x : ℝ) : |x*center b j| ≤ |x| := by
      rw [abs_mul,abs_of_nonneg (centerBounds b j).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (centerBounds b j).2
    simp only [map_mul,eval_X,tiltX]
    refine ⟨(hm _ _).trans (h1.trans (by linarith)),?_,?_⟩
    · intro i
      rw [show eval (center (bump a i)) P * center (bump a i) j -
          eval (center a) P * center a j =
          (eval (center (bump a i)) P-eval (center a) P)*center (bump a i) j +
          eval (center a) P*(center (bump a i) j-center a j) by ring]
      refine (abs_add_le _ _).trans ((add_le_add ((hm _ _).trans (h2 i)) ?_).trans_eq
        (show c/mass a + c*(2/mass a) = 3*c/mass a by ring))
      rw [abs_mul]
      exact mul_le_mul h1 (centerMove a i j) (abs_nonneg _) hc
    · rw [← sub_mul]
      refine (hm _ _).trans ((abs_sub_le _ (eval (center (bump a j)) P) _).trans
        ((add_le_add (h (bump a j)).2.2 (h2 j)).trans ?_))
      rw [bmass]
      have he := div_le_div_of_nonneg_left hc hl (by linarith : mass a ≤ mass a+2)
      rw [mul_div_assoc]
      linarith [div_nonneg hc hl.le]

def simplex (x : ι → ℝ) := (∀ i,0 ≤ x i) ∧ ∑ i,x i = 1

theorem nonnegative (P : Poly ι) (h : ∀ x,simplex x → 0 ≤ eval x P) :
    0 ≤ moment (Fintype.card ι) P := by
  by_contra! hn
  obtain ⟨c,hc,hb⟩ := bounds P
  obtain ⟨n,h1⟩ := exists_nat_gt (c / -moment (Fintype.card ι) P)
  obtain ⟨a,h2,h3⟩ := far P n
  have h4 := (abs_le.mp (hb a).2.2).1
  have h5 := h (center a) ⟨fun i => (centerBounds a i).1,centerSum a⟩
  have h6 := (div_lt_iff₀ (mpos a)).mpr
    ((div_lt_iff₀' (neg_pos.mpr hn)).mp (h1.trans_le h2))
  linarith

theorem rangeMoment (P : Poly ι) {l u : ℝ} (h : ∀ x,simplex x → l ≤ eval x P ∧ eval x P ≤ u) :
    l ≤ moment (Fintype.card ι) P ∧ moment (Fintype.card ι) P ≤ u := by
  have h1 := nonnegative (P-C l) (fun x hx => by simpa [eval_C] using sub_nonneg.mpr (h x hx).1)
  have h2 := nonnegative (C u-P) (fun x hx => by simpa [eval_C] using sub_nonneg.mpr (h x hx).2)
  change 0 ≤ functional _ _ at h1 h2
  have he (z : ℝ) : functional (Fintype.card ι) (C z : Poly ι) = z :=
    (tiltZero (C z : Poly ι)).symm.trans (tiltC _ z)
  rw [map_sub,he] at h1 h2
  exact ⟨sub_nonneg.mp h1,sub_nonneg.mp h2⟩

end Urn
end
end
end Multipartite
