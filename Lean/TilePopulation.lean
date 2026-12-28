module
public import Width
public import Channels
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

variable {P : Cuts (Fin n)} {p : ℝ}

def systemTile (Q : Cuts (Fin n)) (T : Table r n) (i j : Fin r) :=
  tile Q (fun x y => T.val i x j y)

theorem tileSym (Q : Cuts (Fin n)) (T : Table r n) (i j x y) :
    systemTile Q T i j x y = systemTile Q T j i y x := by
  unfold systemTile tile
  rw [prodE,prodE,commuteE]
  exact congrArg E₀ (funext fun a => congrArg E₀ (funext fun b => T.symm _ _ _ _))

theorem systemMean (Q : Cuts (Fin n)) (T : Table r n) (i j x) :
    E₀ (systemTile Q T i j x) = cellMean Q (fun z => avg T i z j) x := by
  rw [systemTile,tileAvg]
  simp only [E₀,Fintype.card_fin,avg]

def population (hr : 3 ≤ r) (L : Plan m n P) (Q : Cuts (Fin n)) (T : Table r n)
    (ht : Regular T) (hf : ∀ i a j,i ≠ j → p ≤ avg T i a j) : Cloud r m n 0 p := by
  have h (i : Fin r) : ∃ j,i ≠ j := by
    let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,hj.symm⟩
  choose k hk using h
  refine {
    X := fun i x a j y b => systemTile Q T i j (L.atIndex x a) (L.atIndex y b)
    Y := fun _ _ _ _ _ => 0
    d := fun i x a => cellMean Q (fun z => avg T i z (k i)) (L.atIndex x a)
    bounds := fun i _ _ j _ _ => tileRange (fun a b => T.bounds i a j b) _ _ _
    symm := fun _ _ _ _ _ _ => tileSym _ _ _ _ _ _
    bounded := by simp
    valid := by simp
    rows := ?_
    floor := ?_ }
  · intro i x a j hij
    rw [L.uniform (systemTile Q T i j (L.atIndex x a)),systemMean]
    exact congrArg (fun f => cellMean Q f (L.atIndex x a)) (funext fun z => ht i z j _ hij (hk i))
  · intro i x a
    unfold cellMean
    exact (constE (α := Cell Q (L.atIndex x a)) p).symm.le.trans (monoE fun z => hf i z.val _ (hk i))

set_option maxHeartbeats 800000 in
theorem populationEnergy [NeZero m] [NeZero n] (hr : 3 ≤ r)
    (L : Plan m n P) (Q : Cuts (Fin n)) (T : Table r n)
    (ht : Regular T) (hf : ∀ i a j,i ≠ j → p ≤ avg T i a j) (i j) :
    (population hr L Q T ht hf).energy i j ≤
      2*E₂ (fun x y => (systemTile Q T i j x y-systemTile P T i j x y)^2)+2*((2:ℝ)^P.card/m) :=
  widthEnergy L (systemTile Q T i j) (systemTile P T i j) (tileRange (fun a b => T.bounds i a j b) P) (tileRefines (Subset.refl P) _)

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
