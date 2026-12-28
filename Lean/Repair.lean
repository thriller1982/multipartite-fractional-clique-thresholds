module
public import Tables
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Correction
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev Vector (n : ℕ) := Fin n → ℝ
def row (B : Mat n) (i : Fin n) := ∑ j,B i j
def col (B : Mat n) (j : Fin n) := ∑ i,B i j
def overlap (B : Mat n) (j k : Fin n) := ∑ i,B i j*B i k
def initial (B : Mat n) (e : Vector n) (i j : Fin n) := e i*B i j/row B i
def residual (B : Mat n) (e f : Vector n) (j : Fin n) := f j-col (initial B e) j
def flow (B : Mat n) (z : Vector n) (i j k : Fin n) :=
  (z j-z k)/(n:ℝ)*(B i j*B i k/overlap B j k)
def fixMatrix (B : Mat n) (e f : Vector n) (i j : Fin n) :=
  initial B e i j + ∑ k,flow B (residual B e f) i j k

structure Dense (B : Mat n) : Prop where
  entry : ∀ i j,0 ≤ B i j ∧ B i j ≤ 1
  rows : ∀ i,2*(n:ℝ)/3 ≤ row B i
  cols : ∀ j,2*(n:ℝ)/3 ≤ col B j

variable {B : Mat n} {e f : Vector n} {h : ℝ}

theorem overlapBound (hb : Dense B) (j k : Fin n) : (n:ℝ)/3 ≤ overlap B j k := by
  have hp (i : Fin n) : B i j+B i k-1 ≤ B i j*B i k := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hb.entry i j).2) (sub_nonneg.mpr (hb.entry i k).2)]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hp i)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ ≤ col B j+col B k-_
  linarith [hb.cols j,hb.cols k]

theorem rowExact (hb : Dense B) (hn : 0 < (n:ℝ)) (e f : Vector n) (i : Fin n) :
    row (fixMatrix B e f) i = e i := by
  have hr : 0 < row B i := by linarith [hb.rows i]
  let z := residual B e f
  have neg (j k : Fin n) : flow B z i j k = -flow B z i k j := by
    have he : overlap B j k = overlap B k j := by simp [overlap,mul_comm]
    unfold flow; rw [he]; ring
  have hsum : ∑ j,∑ k,flow B z i j k = 0 := by
    have hh : ∑ j,∑ k,flow B z i j k = ∑ j,∑ k,-flow B z i k j :=
      sum_congr rfl fun j _ => sum_congr rfl fun k _ => neg j k
    simp only [sum_neg_distrib] at hh
    rw [sum_comm (f := fun j k => flow B z i k j)] at hh
    linarith
  unfold row fixMatrix
  rw [sum_add_distrib,hsum,add_zero]
  simp only [initial,div_eq_mul_inv,← sum_mul,← mul_sum]
  change e i*row B i*(row B i)⁻¹ = _
  rw [mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]

theorem colExact (hb : Dense B) (hn : 0 < (n:ℝ))
    (he : ∑ i,e i = ∑ j,f j) (j : Fin n) :
    col (fixMatrix B e f) j = f j := by
  let z := residual B e f
  have hz : ∑ k,z k = 0 := by
    unfold z residual col initial
    rw [sum_sub_distrib,sum_comm]
    have h1 (i : Fin n) : ∑ k,e i*B i k/row B i = e i := by
      have hp : 0 < row B i := by linarith [hb.rows i]
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      change e i*row B i*(row B i)⁻¹ = _
      rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
    simp_rw [h1,he,sub_self]
  have h2 (k : Fin n) : ∑ i,flow B z i j k = (z j-z k)/(n:ℝ) := by
    have hp : 0 < overlap B j k := by linarith [overlapBound hb j k]
    unfold flow
    rw [← mul_sum]; simp only [div_eq_mul_inv,← sum_mul]
    change _*(overlap B j k*(overlap B j k)⁻¹) = _
    rw [mul_inv_cancel₀ hp.ne',mul_one]
  have h3 : ∑ i,∑ k,flow B z i j k = z j := by
    rw [sum_comm]; simp_rw [h2]
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,hz,sub_zero,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  unfold col fixMatrix; rw [sum_add_distrib,h3]
  unfold z residual col; ring

theorem initialBound (hb : Dense B) (hn : 0 < (n:ℝ)) (he : ∀ i,|e i| ≤ h)
    (i j : Fin n) : |initial B e i j| ≤ 3*h/(2*n)*B i j := by
  have hr : 0 < row B i := by linarith [hb.rows i]
  have h0 := (abs_nonneg _).trans (he i)
  unfold initial
  rw [abs_div,abs_mul,abs_of_pos hr,abs_of_nonneg (hb.entry i j).1,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (hb.entry i j).1
  rw [div_le_div_iff₀ hr (by linarith : (0:ℝ) < 2*n)]
  nlinarith [mul_le_mul_of_nonneg_right (hb.rows i) h0,mul_le_mul_of_nonneg_right (he i) hn.le]

theorem residualBound (hb : Dense B) (hn : 0 < (n:ℝ)) (he : ∀ i,|e i| ≤ h)
    (hf : ∀ j,|f j| ≤ h) (j : Fin n) : |residual B e f j| ≤ 5*h/2 := by
  have h0 := (abs_nonneg _).trans (hf j)
  have hb' : 0 ≤ 3*h/(2*n) := div_nonneg (by linarith) (by linarith)
  have hi : |col (initial B e) j| ≤ 3*h/2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
      (initialBound hb hn he i j).trans (mul_le_of_le_one_right hb' (hb.entry i j).2))).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp; exact le_rfl
  exact (abs_sub _ _).trans (by linarith [hf j])


theorem entryBound (hb : Dense B) (hn : 0 < (n:ℝ)) (he : ∀ i,|e i| ≤ h)
    (hf : ∀ j,|f j| ≤ h) (i j : Fin n) : |fixMatrix B e f i j| ≤ 17*h/n*B i j := by
  let z := residual B e f
  have h0 := (abs_nonneg _).trans (he i)
  have hf' (k : Fin n) : |flow B z i j k| ≤ (5*h/(n:ℝ))*(B i j*3/n) := by
    have hp : 0 < overlap B j k := by linarith [overlapBound hb j k]
    have hn' := mul_nonneg (hb.entry i j).1 (hb.entry i k).1
    unfold flow
    rw [abs_mul,abs_div,abs_of_pos hn,abs_of_nonneg (div_nonneg hn' hp.le)]
    apply mul_le_mul _ _ (div_nonneg hn' hp.le) (div_nonneg (by linarith) hn.le)
    · apply div_le_div_of_nonneg_right _ hn.le
      exact (abs_sub _ _).trans (by unfold z; linarith [residualBound hb hn he hf j,residualBound hb hn he hf k])
    · rw [div_le_div_iff₀ hp hn]
      linarith [mul_le_mul_of_nonneg_left (overlapBound hb j k) (hb.entry i j).1,
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hb.entry i j).1 (hb.entry i k).2) hn.le]
  have hsum : |∑ k,flow B z i j k| ≤ 15*h/n*B i j := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hf' k).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp; linarith
  unfold fixMatrix
  refine (abs_add_le _ _).trans ((add_le_add (initialBound hb hn he i j) hsum).trans ?_)
  field_simp; nlinarith [mul_nonneg h0 (hb.entry i j).1]

theorem linearity (B : Mat n) (e f e' f' : Vector n) (a : ℝ) :
    fixMatrix B (fun i => a*e i+e' i) (fun j => a*f j+f' j) =
      fun i j => a*fixMatrix B e f i j+fixMatrix B e' f' i j := by
  have h1 (i j : Fin n) : initial B (fun i => a*e i+e' i) i j =
      a*initial B e i j+initial B e' i j := by unfold initial; ring
  have h2 (j : Fin n) : residual B (fun i => a*e i+e' i) (fun j => a*f j+f' j) j =
      a*residual B e f j+residual B e' f' j := by
    unfold residual col; simp_rw [h1,sum_add_distrib,← mul_sum]; ring
  have h3 (i j k : Fin n) :
      flow B (residual B (fun i => a*e i+e' i) (fun j => a*f j+f' j)) i j k =
      a*flow B (residual B e f) i j k+flow B (residual B e' f') i j k := by
    unfold flow; rw [h2,h2]; ring
  funext i j
  unfold fixMatrix; simp_rw [h1,h3,sum_add_distrib,← mul_sum]; ring

theorem repair (hb : Dense B) (hn : 0 < n)
    (ht : ∑ i,e i = ∑ j,f j) (he : ∀ i,|e i| ≤ h) (hf : ∀ j,|f j| ≤ h) :
    row (fixMatrix B e f) = e ∧ col (fixMatrix B e f) = f ∧
      ∀ i j,|fixMatrix B e f i j| ≤ 17*h/n*B i j := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨funext (rowExact hb hp e f),funext (colExact hb hp ht),entryBound hb hp he hf⟩

#print axioms repair
#print axioms linearity
end Correction
end
end
end Multipartite
