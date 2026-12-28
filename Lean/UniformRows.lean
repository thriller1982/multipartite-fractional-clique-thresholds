module
public import ConditionalLink
public import Boundary
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def rowCap (r : ℕ) (e t : ℝ) :=
  ((r:ℝ)^2*((r:ℝ)*(2/e)*r + (r:ℝ)^2*(r:ℝ)^2*(2/e)) +
    (1+t)*((r:ℝ)^2*((r:ℝ)^2*(2/e))))/(2*t)

theorem uniformRows (hr : 3 ≤ r) (hn : 0 < n) {p e t : ℝ}
    (he : 0 < e) (he' : e < 1) (hL : (r:ℝ)*(1-p) ≤ 1-e)
    (ht : 0 < t) (ht' : t ≤ 1) (hslack : (r:ℝ)-1 ≤ (r:ℝ)*(p-2*t))
    (A : Certificate r n p) (i a) :
    loadRow A.X A.Y i a ≤ n*rowCap r e t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h0 : 0 < p-2*t := pos_of_mul_pos_right (by linarith : 0 < (r:ℝ)*(p-2*t)) (by positivity)
  have ht0 : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,ht'⟩
  let T := moveTable A ht0
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  let d := ∑ b,T.val i a j b
  have h1 : (p-2*t)*n ≤ d := (le_div_iff₀ hp).mp (moveFloor hn A ht0 i a j hj.symm)
  have hd : 0 < d := (mul_pos h0 hp).trans_le h1
  have hd' : d ≤ n := by simpa [d] using sum_le_sum (s := univ) fun b _ => (T.bounds i a j b).2
  have hs : ((r:ℝ)-1)*n ≤ r*d := by
    linarith [mul_le_mul_of_nonneg_right hslack hp.le,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)]
  have hm (k) (hk : i ≠ k) : ∑ b,T.val i a k b = d :=
    (div_left_inj₀ hp.ne').mp (moveRegular A ht0 i a k j hk hj.symm)
  have hl := lowerLink hr hn A.X T A.Y A.valid he he' (Nat.cast_nonneg r) hL A.floor i a hd hd' hs hm
  rw [A.norm,show ((r:ℝ)/n)^2*(2/e)*(n:ℝ)^2 = (r:ℝ)^2*(2/e) by field_simp] at hl
  have hu := conditionalBound hr hn A he he' hL i a
  have hm' := movedRow A ht0 i a
  unfold T at hl
  unfold rowCap
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hu,hm',mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+t by positivity)]

theorem roomBelow (hr : 3 ≤ r) :
    ∃ e t q : ℝ,0 < e ∧ e < 1 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < q ∧ q < threshold r ∧
    ∀ p : ℝ,q ≤ p → (r:ℝ)*(1-p) ≤ 1-e ∧ (r:ℝ)-1 ≤ (r:ℝ)*(p-2*t) := by
  have h := thresholdLower hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  let e := 1/(2*((r:ℝ)+1))
  let t := e/(2*(r:ℝ))
  let q := 1-(1-e)/r
  have hp : 0 < e := by unfold e;positivity
  have he : e < 1 := by unfold e;rw [div_lt_iff₀ (by positivity)];linarith
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ 1 := by unfold t;rw [div_le_iff₀ (by positivity)];linarith
  have hq : 0 < q := by unfold q;rw [sub_pos,div_lt_iff₀ (by positivity)];linarith
  have hq' : q < 1-1/((r:ℝ)+1) := by
    unfold q e
    field_simp
    linarith
  refine ⟨e,t,q,hp,he,ht,ht',hq,hq'.trans_le h,fun p hqp => ?_⟩
  have h1 : (r:ℝ)*(1-q) = 1-e := by unfold q;field_simp;ring
  have h2 : (r:ℝ)*(2*t) = e := by unfold t;field_simp
  have h3 := mul_le_mul_of_nonneg_left hqp (Nat.cast_nonneg (α := ℝ) r)
  constructor <;> linarith

end Formula
end
end
end Multipartite
