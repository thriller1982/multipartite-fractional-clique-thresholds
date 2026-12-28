module
public import Counting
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

variable {α : Type} [Fintype α] [Nonempty α]

def expPrice (k : ℝ) (Y : Kernels r α) : Kernels r α := fun q a b => exp (-k*Y q a b)
def tiled (P : Cuts α) (Y : Kernels r α) : Kernels r α := fun q => tile P (Y q)

theorem volumeBound {k : ℝ} (hk : 0 < k) (Y : Kernels r α)
    (hy : ∀ v,0 ≤ ∑ p,factor Y v p) : volume (expPrice k Y) ≤ 1 := by
  refine (monoE (g := fun _ => 1) ?_).trans_eq (constE _)
  intro v
  simp only [factor,expPrice,← exp_sum,← mul_sum,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy v)

omit [Fintype α] [Nonempty α] in
theorem volumeControl (r : ℕ) {C k : ℝ} (hc : 0 ≤ C) (hk : 0 < k) :
    ∃ l : ℕ,∀ (α : Type) [Fintype α] [Nonempty α] (Y : Kernels r α),
      (∀ q a b,|Y q a b| ≤ C) → (∀ v,0 ≤ ∑ p,factor Y v p) →
      ∀ P : Cuts α,∃ Q : Cuts α,P ⊆ Q ∧ Q.card ≤ P.card+l ∧
        volume (tiled Q (expPrice k Y)) ≤ 2 := by
  let B := exp (k*C)
  let N := Fintype.card (Pair r)
  have hb : 1 ≤ B := one_le_exp_iff.mpr (by positivity)
  have hb' : 0 < B := by linarith
  let d := 1/(((N:ℝ)+1)*B^N*B^N)
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨l,hl⟩ := weakTiles (Pair r) (B := B) hd
  refine ⟨l,?_⟩
  intro α _ _ Y hY hy P
  have h (q a b) : 0 ≤ expPrice k Y q a b ∧ expPrice k Y q a b ≤ B := by
    refine ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hY q a b)).1 hk.le]
  obtain ⟨Q,hq,hc',ha⟩ := hl α (expPrice k Y)
    (fun q a b => (abs_of_nonneg (h q a b).1).le.trans (h q a b).2) P
  refine ⟨Q,hq,hc',?_⟩
  have ht := countTiles hb Q _ h ha univ
  rw [card_univ,show mixTiles Q (expPrice k Y) univ = tiled Q (expPrice k Y) by
    funext q;simp [mixTiles,tiled]] at ht
  have hs : (N:ℝ)*(B^N*(B^N*d)) ≤ 1 := by
    unfold d;field_simp;linarith
  unfold N at hs
  linarith [volumeBound hk Y hy]

def softTiles (P : Cuts α) (k : ℝ) (Y : Kernels r α) : Kernels r α :=
  fun q x y => soft k (fun a : Cell P x × Cell P y => Y q a.1.val a.2.val)

omit [Nonempty α] in
theorem tiledCharge (P : Cuts α) {k : ℝ} (hk : 0 < k) (Y : Kernels r α) (v : Fin r → α) :
    -(∑ q,factor (softTiles P k Y) v q) ≤ 1/k*∏ q,factor (tiled P (expPrice k Y)) v q := by
  have h (q) : factor (tiled P (expPrice k Y)) v q = exp (-k*factor (softTiles P k Y) v q) :=
    (softExp hk _).symm
  simp_rw [h]
  rw [← exp_sum,← mul_sum,one_div,← div_eq_inv_mul,le_div_iff₀ hk]
  linarith [add_one_le_exp (-k*∑ q,factor (softTiles P k Y) v q)]

theorem tiledCost (P : Cuts α) {k : ℝ} (hk : 0 < k) (Y : Kernels r α) (q : Pair r)
    (X : α → α → ℝ) (hx : ∀ a b,0 ≤ X a b ∧ X a b ≤ 1) :
    E₂ (fun a b => softTiles P k Y q a b * tile P X a b) ≤
      E₂ (fun a b => Y q a b*X a b)+1/k := by
  have hh (a b) : softTiles P k Y q a b * tile P X a b ≤
      tile P (fun i j => Y q i j*X i j) a b + 1/k :=
    softLoss hk (fun z : Cell P a × Cell P b => Y q z.1.val z.2.val)
      (fun z => X z.1.val z.2.val) (fun z => hx _ _)
  refine (mono₂ hh).trans_eq ?_
  rw [← meanTile P (fun a b => Y q a b*X a b)]
  simp only [E₂,addE,constE]

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
