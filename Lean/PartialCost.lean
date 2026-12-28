module
public import OrderingCost
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {ι α : Type} [DecidableEq ι] [Fintype α]

def jointCost (S : Finset ι) (f g : ι → α → ℝ) (P : ι → α → ι → α → ℝ) (x : ι → α) :=
  (∑ i ∈ S,(f i (x i)+g i (x i))) + ∑ i ∈ S,∑ j ∈ S,P i (x i) j (x j)

def charge (P : ι → α → ι → α → ℝ) (i : ι) (a : α) (j : ι) (b : α) :=
  P i a j b + P j b i a

def afterPick (g : ι → α → ℝ) (P : ι → α → ι → α → ℝ) (i : ι) (a : α) :=
  fun j b => g j b+charge P i a j b

omit [Fintype α] in
theorem costStep (S : Finset ι) (f g : ι → α → ℝ) (P : ι → α → ι → α → ℝ)
    (i : ι) (hi : i ∈ S) (a : α) (x : ι → α) (hd : P i a i a = 0) :
    jointCost S f g P (Function.update x i a) =
      f i a+g i a+jointCost (S.erase i) f (afterPick g P i a) P x := by
  let y := Function.update x i a
  let T := S.erase i
  have hy (j : ι) (hj : j ∈ T) : y j = x j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  have h0 : y i = a := Function.update_self _ _ _
  have hs (j) (hj : j ∈ T) :
      ∑ k ∈ S,P j (y j) k (y k) = P j (x j) i a + ∑ k ∈ T,P j (x j) k (x k) := by
    rw [← add_sum_erase _ _ hi,h0,hy j hj]
    exact congrArg (_+·) (sum_congr rfl fun k hk => by rw [hy k hk])
  have h1 : ∑ k ∈ S,P i a k (y k) = ∑ k ∈ T,P i a k (x k) := by
    rw [← add_sum_erase _ _ hi,h0,hd,zero_add]
    exact sum_congr rfl fun k hk => by rw [hy k hk]
  have h2 : ∑ k ∈ T,(f k (y k)+g k (y k)) = ∑ k ∈ T,(f k (x k)+g k (x k)) :=
    sum_congr rfl fun k hk => by rw [hy k hk]
  change jointCost S f g P y = _
  unfold jointCost
  rw [← add_sum_erase _ (fun k => f k (y k)+g k (y k)) hi,
    ← add_sum_erase _ (fun j => ∑ k ∈ S,P j (y j) k (y k)) hi,h0,h1,h2,sum_congr rfl hs]
  simp only [afterPick,charge,sum_add_distrib,T]
  ring

omit [Fintype α] in
theorem forbiddenCost (w : α → ℝ) (hw : ∀ x,0 ≤ w x) (S T : Finset α)
    (k : ℝ) (hs : ∑ x ∈ S,w x ≤ k) (ht : ∑ x ∈ T,w x ≤ 1) [DecidableEq α] :
    ∑ x ∈ S ∪ T,w x ≤ k+1 := by
  have h : (∑ x ∈ S ∪ T,w x)+(∑ x ∈ S ∩ T,w x) =
      (∑ x ∈ S,w x)+(∑ x ∈ T,w x) := sum_union_inter
  linarith [sum_nonneg (s := S ∩ T) fun x _ => hw x]

end Formula
end
end
end Multipartite
