module
public import Trim
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem doubleCard (r n : ℕ) : Fintype.card (Double r n) = D r n := by
  simp [Double,D,sq,cardPair]

def countAt (z : Double r n → Word r n) (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) :=
  ∑ d, if z d i = x ∧ z d j = y then (1:ℝ) else 0

theorem countBounds {z : Double r n → Word r n} (hz : ∀ d,incidence (z d) d = 1)
    (i x j y) (hij : i ≠ j) : 1 ≤ countAt z i x j y ∧ countAt z i x j y ≤ (D r n:ℝ) := by
  unfold countAt
  constructor
  · obtain ⟨d,hd⟩ : ∃ d,z d i = x ∧ z d j = y := by
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨(⟨(i,j),h⟩,x,y),by simpa [incidence] using hz (⟨(i,j),h⟩,x,y)⟩
      · exact ⟨(⟨(j,i),h⟩,y,x),by simpa [incidence,and_comm] using hz (⟨(j,i),h⟩,y,x)⟩
    have h := single_le_sum (s := univ)
      (f := fun e => if z e i = x ∧ z e j = y then (1:ℝ) else 0)
      (fun _ _ => by split <;> simp) (mem_univ d)
    rwa [ite_eq_left hd] at h
  · refine le_trans (b := ∑ _ : Double r n,(1:ℝ)) (sum_le_sum fun d _ => ?_) ?_
    · split <;> simp
    simp [D,cardPair,sq]

def zeroTable (z : Double r n → Word r n) (hz : ∀ d,incidence (z d) d = 1) : Table r n where
  val i x j y := if i = j then 0 else (countAt z i x j y - 1)/(D r n:ℝ)
  symm i x j y := by simp [countAt,and_comm,eq_comm]
  bounds i x j y := by
    split
    · simp
    next hij =>
      obtain ⟨h1,h2⟩ := countBounds hz i x j y hij
      exact ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by linarith)).mpr (by linarith)⟩

theorem zeroRegular (z : Double r n → Word r n) (hz : ∀ d,incidence (z d) d = 1) :
    Regular (zeroTable z hz) := by
  intro i x j k hij hik
  have he (l : Fin r) : ∑ y,countAt z i x l y = ∑ d,if z d i = x then (1:ℝ) else 0 := by
    unfold countAt
    rw [sum_comm]
    simp [ite_and]
  simp only [avg,zeroTable,ite_eq_right hij,ite_eq_right hik,div_eq_mul_inv,← sum_mul,
    sum_sub_distrib,he]

theorem priceMass (hr : 3 ≤ r) (hn : 0 < n) (c : Double r n → ℝ) :
    ∑ a,wordPrice c a = (∑ b,c b)*(n:ℝ)^(r-2) := by
  unfold wordPrice
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum]
  exact congrArg (c b * ·) (pairConst hr hn _ _ _ _ b.1.property.ne)

theorem priceZero (z : Double r n → Word r n) (hz : ∀ d,incidence (z d) d = 1)
    (c : Double r n → ℝ) (hc : ∀ d,wordPrice c (z d) = 0) :
    ∑ b,c b * entry (zeroTable z hz) b = -(∑ b,c b)/(D r n:ℝ) := by
  have he : ∑ b : Double r n,c b * countAt z b.1.val.1 b.2.1 b.1.val.2 b.2.2 = 0 := by
    simp only [countAt,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun d _ => hc d
  have hv (b : Double r n) : entry (zeroTable z hz) b =
      (countAt z b.1.val.1 b.2.1 b.1.val.2 b.2.2-1)/(D r n:ℝ) := by
    simp [entry,zeroTable,b.1.property.ne]
  simp only [hv,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sub,mul_one,sum_sub_distrib,he,zero_sub]

end Formula
end
end
end Multipartite
