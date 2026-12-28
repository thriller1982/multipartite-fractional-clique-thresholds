module
public import PricePenalty
public import TilePopulation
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

variable {P : Cuts (Fin n)} {C k : ℝ} [NeZero n] [NeZero m]

omit [NeZero m] in
theorem meanSelected (L : Plan m n P) (Q : Cuts (Fin n)) (T : Table r n)
    (Y : Price r n) (q : Pair r) (hk : 0 < k) :
    E₀ (fun s : Trial r m n => E₀ fun x => E₀ fun y =>
      selected L (softTiles Q k Y) s q x y *
        systemTile Q T q.val.1 q.val.2 (L.atIndex x (s (q.val.1,x))) (L.atIndex y (s (q.val.2,y)))) ≤
      E₂ (fun a b => Y q a b*T.val q.val.1 a q.val.2 b)+1/k := by
  let f := fun a b => softTiles Q k Y q a b*systemTile Q T q.val.1 q.val.2 a b
  refine le_trans (le_of_eq ?_) (tiledCost Q hk Y q _ (fun a b => T.bounds q.val.1 a q.val.2 b))
  refine Eq.trans ?_ (planPair L f)
  rw [commuteE]
  refine congrArg E₀ (funext fun x => ?_)
  rw [commuteE]
  exact congrArg E₀ (funext fun y => pairE (show (q.val.1,x) ≠ (q.val.2,y) by simp [q.property.ne])
    (fun a b => f (L.atIndex x a) (L.atIndex y b)))

theorem safeMean (L : Plan m n P) (Q : Cuts (Fin n)) (T : Table r n)
    (Y : Price r n) (hk : 0 < k) (hc : 0 ≤ C)
    (hv : volume (tiled Q (expPrice k Y)) ≤ 2) (q : Pair r) :
    E₀ (fun s : Trial r m n => E₀ fun x => E₀ fun y =>
      safe L Q Y C k s q x y *
        systemTile Q T q.val.1 q.val.2 (L.atIndex x (s (q.val.1,x))) (L.atIndex y (s (q.val.2,y)))) ≤
      E₂ (fun a b => Y q a b*T.val q.val.1 a q.val.2 b)+(1/k+Fintype.card (Word r m)*(1/k*2)) := by
  suffices h : ∀ (s : Trial r m n) (x y : Fin m),
      let z := systemTile Q T q.val.1 q.val.2 (L.atIndex x (s (q.val.1,x))) (L.atIndex y (s (q.val.2,y)))
      safe L Q Y C k s q x y*z ≤ selected L (softTiles Q k Y) s q x y*z+penalty L Q Y k s by
    have hu := monoE fun s => monoE fun x => monoE fun y => h s x y
    simp only [addE,constE] at hu
    rw [← add_assoc]
    exact hu.trans (add_le_add (meanSelected L Q T Y q hk) (penMean L Q Y hk hv))
  intro s x y z
  have hp : 0 ≤ penalty L Q Y k s := sum_nonneg (fun v _ => penNonneg L Q Y hk s v)
  have hz : z ≤ 1 := (tileRange (fun a b => T.bounds q.val.1 a q.val.2 b) Q _ _).2
  rw [safe,add_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (le_min hc hp) hz).trans (min_le_right _ _))

theorem priceBudget (hr : 3 ≤ r) (L : Plan m n P) (Q : Cuts (Fin n)) (T : Table r n)
    (Y : Price r n) (hk : 0 < k) (hc : 0 ≤ C)
    (hv : volume (tiled Q (expPrice k Y)) ≤ 2)
    {p : ℝ} (ht : Regular T) (hf : ∀ i a j,i ≠ j → p ≤ avg T i a j) :
    E₀ (fun s => value (safe L Q Y C k s) ((population hr L Q T ht hf).table s)) ≤
      value Y T+Fintype.card (Pair r)*(1/k+Fintype.card (Word r m)*(1/k*2)) := by
  simp only [value,Cloud.sameMean]
  rw [sumE]
  have hh := sum_le_sum (s := univ) fun q _ => safeMean L Q T Y hk hc hv q
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  exact hh

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
