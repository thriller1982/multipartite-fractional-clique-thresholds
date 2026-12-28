module
public import Evaluation
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem amplifyGap (hr : 3 ≤ r) (hn : r ≤ n) {t : ℝ} (hw : t ≤ W r n-1/(n:ℝ))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 1+(1-t)/(2*n*D r n:ℝ) ≤ v) :
    1+1/(4*(N r n:ℝ)^2) ≤ (1-(N r n:ℝ)⁻¹^2)*v + (N r n:ℝ)⁻¹^2*u := by
  obtain ⟨hN,hD,_⟩ := sizes hr hn
  have hx : 27 ≤ (N r n:ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N r n:ℝ) := by linarith
  have hn' : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hdp : 0 < (D r n:ℝ) := by
    have := Nat.choose_pos (by omega : 2 ≤ r)
    unfold D;positivity
  have hb : 3*(n:ℝ)^2*D r n ≤ (N r n:ℝ)^2 := by
    have h3 : 3*n^2 ≤ N r n :=
      (show 3*n^2 ≤ n^3 by nlinarith [Nat.mul_le_mul_right (n^2) (hr.trans hn)]).trans
      (Nat.pow_le_pow_right hn' hr)
    rw [sq (N r n:ℝ)]
    exact_mod_cast Nat.mul_le_mul h3 hD
  have ht : 1/(n:ℝ) ≤ 1-t := by linarith [(W_bounds r n).2]
  have hv' : 1+3/(2*(N r n:ℝ)^2) ≤ v := by
    refine le_trans ?_ hv
    apply add_le_add le_rfl
    refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity))
    field_simp
    linarith
  have hh : 0 ≤ 1-(N r n:ℝ)⁻¹^2 := by
    rw [inv_pow]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hv' hh)
    (mul_nonneg (sq_nonneg _) hu))
  rw [add_zero]
  field_simp
  nlinarith

def complement (T : Table r n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) : Table r n where
  val i x j y := 1-(1-t)*T.val i x j y
  symm i x j y := by rw [T.symm]
  bounds i x j y := by
    obtain ⟨ha,hb⟩ := T.bounds i x j y
    constructor <;> nlinarith

theorem complementAvg (T : Table r n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hn : 0 < n) (i x j) : avg (complement T t ht ht') i x j = 1-(1-t)*avg T i x j := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp [avg,complement,sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc,hp.ne']

theorem affineBound (hr : 3 ≤ r) (hn : 0 < n) (T : Table r n) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (ha : ∀ i x j,i ≠ j → t ≤ avg T i x j)
    {w : J r n → ℝ} (h : realizes w (complement T t ht ht')) (l : Label r n) :
    0 ≤ evalJ w (point t l) ∧ evalJ w (point t l) ≤ 1 := by
  rcases l with ⟨_|⟨i,x⟩,b⟩
  · rw [evalNone hn h]
    exact (complement T t ht ht').bounds _ _ _ _
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have h1 := ha i x j hj.symm
  have h2 : avg T i x j ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
    simpa using (sum_le_sum (s := univ) (fun y _ => (T.bounds i x j y).2))
  have he : entry (complement T t ht ht') b = 1-(1-t)*entry T b := rfl
  have hb : 0 ≤ entry T b ∧ entry T b ≤ 1 := T.bounds _ _ _ _
  rw [evalSome hr hn h t b i x j hj.symm,complementAvg _ _ _ _ hn,he,
    show (1-(1-t)*avg T i x j-t*(1-(1-t)*entry T b))/(1-t) =
      1-avg T i x j+t*entry T b by field_simp;ring]
  constructor <;> nlinarith [hb.1,hb.2]

end Formula
end
end
end Multipartite
