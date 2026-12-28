module
public import Perturb
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Sample

def priceOf (Y : Costs r n) : Price r n := fun q x y => Y (q,x,y)

theorem validPrice {Y : Costs r n} (h : ∀ a,0 ≤ wordPrice Y a) :
    feasible (priceOf Y) := by
  intro t
  simpa [wordPrice,incidence,Fintype.sum_prod_type,mul_ite,ite_and,priceOf] using h t

theorem valuePrice (Y : Costs r n) (T : Table r n) :
    value (priceOf Y) T = (∑ b,Y b*entry T b)/(n:ℝ)^2 := by
  simp only [value,priceOf,mean,div_eq_mul_inv,← sum_mul,Fintype.sum_prod_type,entry]
  ring

theorem negativeSample (hr : 3 ≤ r) {p t : ℝ} (hp : 0 ≤ p) (h : p < threshold r)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ n : ℕ,0 < n ∧ ∃ (T : Table r n) (Y : Price r n), Regular T ∧
      (∀ i x j,i ≠ j → p-2*t ≤ avg T i x j) ∧ feasible Y ∧
      value Y T = -t/(1+t) ∧ value (fun q x y => |Y q x y|) T ≤ 1 := by
  obtain ⟨n,hn,⟨A⟩⟩ := normalizedBoundary hr hp h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨n,hn,moveTable A ht,priceOf A.Y,moveRegular A ht,moveFloor hn A ht,
    validPrice A.valid,?_,?_⟩
  · rw [valuePrice,moveContact,mul_div_cancel_right₀ _ (by positivity)]
  change value (priceOf (fun b => |A.Y b|)) _ ≤ _
  rw [valuePrice,div_le_one (by positivity),← A.norm]
  unfold expense
  apply sum_le_sum
  intro b _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have he : entry (moveTable A ht) b = moved A ht b := by
    rcases b with ⟨⟨⟨i,j⟩,hij⟩,x,y⟩
    change i < j at hij
    simp [entry,moveTable,hij.ne,indexOfEdge,hij]
  rw [he,moved,div_le_iff₀ (by linarith [ht.1])]
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (A.bounded b)).2 ht.1]

end Formula
end
end
end Multipartite
