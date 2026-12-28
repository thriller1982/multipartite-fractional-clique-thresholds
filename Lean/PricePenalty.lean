module
public import PlanWord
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

variable {P : Cuts (Fin n)} {C k : ℝ}

def selected (L : Plan m n P) (Y : Kernels r (Fin n)) (s : Trial r m n) : Price r m :=
  fun q x y => Y q (L.atIndex x (s (q.val.1,x))) (L.atIndex y (s (q.val.2,y)))

def penalty (L : Plan m n P) (Q : Cuts (Fin n)) (Y : Kernels r (Fin n)) (k : ℝ)
    (s : Trial r m n) :=
  ∑ v : Word r m,1/k*∏ q,factor (tiled Q (expPrice k Y)) (selectWord L s v) q

theorem penNonneg (L : Plan m n P) (Q : Cuts (Fin n)) (Y : Kernels r (Fin n))
    (hk : 0 < k) (s : Trial r m n) (v : Word r m) :
    0 ≤ 1/k*∏ q,factor (tiled Q (expPrice k Y)) (selectWord L s v) q := by
  refine mul_nonneg (by positivity) (prod_nonneg fun q _ => ?_)
  unfold factor tiled tile E₀
  exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)

theorem penMean [NeZero n] [NeZero m] (L : Plan m n P) (Q : Cuts (Fin n)) (Y : Kernels r (Fin n))
    (hk : 0 < k) (hv : volume (tiled Q (expPrice k Y)) ≤ 2) :
    E₀ (penalty L Q Y k) ≤ Fintype.card (Word r m)*(1/k*2) := by
  let F := fun u => ∏ q,factor (tiled Q (expPrice k Y)) u q
  have h (s) : penalty L Q Y k s =
      Fintype.card (Word r m)*(1/k*E₀ (fun v => F (selectWord L s v))) := by
    have hp : 0 < (Fintype.card (Word r m):ℝ) := by exact_mod_cast Fintype.card_pos
    unfold penalty E₀ F
    rw [← mul_sum];field_simp
  rw [show penalty L Q Y k = _ from funext h,mulE,mulE,planWord]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)

def safe (L : Plan m n P) (Q : Cuts (Fin n)) (Y : Kernels r (Fin n)) (C k : ℝ)
    (s : Trial r m n) : Price r m :=
  fun q x y => selected L (softTiles Q k Y) s q x y + min C (penalty L Q Y k s)

theorem safeBounds (L : Plan m n P) (Q : Cuts (Fin n)) (Y : Kernels r (Fin n))
    (hc : 0 ≤ C) (hy : ∀ q a b,|Y q a b| ≤ C) (hk : 0 < k) (s : Trial r m n) :
    (∀ q x y,|safe L Q Y C k s q x y| ≤ 2*C) ∧ feasible (safe L Q Y C k s) := by
  have hs (q x y) : |selected L (softTiles Q k Y) s q x y| ≤ C :=
    softBound hk (fun _ => hy _ _ _)
  have hp : 0 ≤ penalty L Q Y k s := sum_nonneg (fun v _ => penNonneg L Q Y hk s v)
  have hu := le_min hc hp
  have hl := min_le_left C (penalty L Q Y k s)
  constructor
  · intro q x y
    unfold safe
    exact abs_le.mpr ⟨by linarith [abs_le.mp (hs q x y)],by linarith [abs_le.mp (hs q x y)]⟩
  intro v
  by_cases h : C ≤ penalty L Q Y k s
  · exact sum_nonneg fun q _ => by
      unfold safe;rw [min_eq_left h]
      linarith [(abs_le.mp (hs q (v q.val.1) (v q.val.2))).1]
  have h1 := (tiledCharge Q hk Y (selectWord L s v)).trans
    (single_le_sum (s := univ) (fun w _ => penNonneg L Q Y hk s w) (mem_univ v))
  unfold safe
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,min_eq_right (le_of_not_ge h)]
  by_cases hem : IsEmpty (Pair r)
  · simp
  have h2 : (1:ℝ) ≤ Fintype.card (Pair r) := by
    let _ := not_isEmpty_iff.mp hem
    exact_mod_cast (Fintype.card_pos (α := Pair r))
  change -(∑ q : Pair r,selected L (softTiles Q k Y) s q (v q.val.1) (v q.val.2)) ≤ penalty L Q Y k s at h1
  linarith [mul_le_mul_of_nonneg_right h2 hp]

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
