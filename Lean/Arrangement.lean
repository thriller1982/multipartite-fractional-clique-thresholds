module
public import Coarse
public import Mathlib.Data.Fin.Tuple.Sort
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
end Formula
namespace Sample
namespace Sampling
open Formula Real

structure Plan (m n : ℕ) (P : Cuts (Fin n)) where
  atIndex : Fin m → Fin n → Fin n
  width : Fin m → ℝ
  pos : ∀ i,0 ≤ width i
  split : ∀ i x y,¬same P (atIndex i x) (atIndex i y) → 1 ≤ width i
  total : ∑ i,width i ≤ (2:ℝ)^P.card
  uniform : ∀ f : Fin n → ℝ,E₀ (fun i => E₀ fun x => f (atIndex i x)) = E₀ f

theorem layout (P : Cuts (Fin n)) (m : ℕ) [NeZero m] [NeZero n] :
    Nonempty (Plan m n P) := by
  let bits := fun x : Fin n => fun b : ↥P => b.val x
  let code := fun x => Fintype.equivFin (↥P → Bool) (bits x)
  let e := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n))
  let f := fun u => code (e.symm u).2
  let permute := Tuple.sort f
  let p := (e.trans permute).trans e.symm
  let a := fun i x => (p (i,x)).2
  let c := fun i x => ((code (a i x)).val : ℝ)
  have hmono (i j : Fin m) (x y : Fin n) (h : x.val+n*i.val ≤ y.val+n*j.val) :
      c i x ≤ c j y := by
    have he : e (i,x) ≤ e (j,y) := h
    apply Nat.cast_le.mpr
    exact (show (code (a i x)).val ≤ (code (a j y)).val from Tuple.monotone_sort f he)
  let L := fun k : ℕ => if hk : k < m then c ⟨k,hk⟩ 0 else (2:ℝ)^P.card
  have lo (i : Fin m) (x) : L i.val ≤ c i x := by
    rw [show L i.val = c i 0 by simp [L]]
    exact hmono _ _ _ _ (by simp)
  have hi (i : Fin m) (x) : c i x ≤ L (i.val+1) := by
    unfold L
    split
    · apply hmono
      simp only [Fin.val_zero,Nat.mul_add,Nat.mul_one]
      omega
    have hx := (code (a i x)).isLt
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hx
    unfold c
    exact_mod_cast hx.le
  refine ⟨⟨a,fun i => L (i.val+1)-L i.val,fun i => sub_nonneg.mpr ((lo i 0).trans (hi i 0)),
    ?_,?_,?_⟩⟩
  · intro i x y h
    have he : (code (a i x)).val ≠ (code (a i y)).val := by
      intro hx
      have hh : bits (a i x) = bits (a i y) := (Fintype.equivFin _).injective (Fin.ext hx)
      exact h fun b hb => congrFun hh ⟨b,hb⟩
    rcases lt_or_gt_of_ne he with h1|h1
    · have h2 : c i x+1 ≤ c i y := by unfold c; exact_mod_cast (Nat.succ_le_of_lt h1)
      linarith [lo i x,hi i y]
    have h2 : c i y+1 ≤ c i x := by unfold c; exact_mod_cast (Nat.succ_le_of_lt h1)
    linarith [lo i y,hi i x]
  · rw [Fin.sum_univ_eq_sum_range (fun k => L (k+1)-L k) m,sum_range_sub]
    have hm : L m = (2:ℝ)^P.card := by simp [L]
    rw [hm]
    exact sub_le_self _ (by unfold L c;split <;> positivity)
  · intro g
    rw [← prodE (fun z : Fin m × Fin n => g (p z).2)]
    have he : E₀ (fun z => g (p z).2) = E₀ (fun z : Fin m × Fin n => g z.2) := by
      unfold E₀
      rw [Equiv.sum_comp p (fun z => g z.2)]
    rw [he,prodE];exact constE (α := Fin m) (E₀ g)

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
