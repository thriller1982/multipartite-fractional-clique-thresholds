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

variable {P : Cuts (Fin n)} [NeZero n] [NeZero m]

def selectWord (L : Plan m n P) (s : Trial r m n) (v : Word r m) :=
  fun i => L.atIndex (v i) (s (i,v i))

theorem planWord (L : Plan m n P) (F : Word r n → ℝ) :
    E₀ (fun s : Trial r m n => E₀ fun v : Word r m => F (selectWord L s v)) = E₀ F := by
  let R := fun (S : Finset (Fin r)) (s : Trial r m n) (v : Word r m) (u : Word r n) =>
    fun i => if i ∈ S then L.atIndex (v i) (s (i,v i)) else u i
  have step (S : Finset (Fin r)) : E₀ (fun s => E₀ fun v => E₀ fun u => F (R S s v u)) = E₀ F := by
    induction S using Finset.induction_on with
    | empty => simp [R,constE]
    | @insert i S hi ih =>
      let G := fun s v u a => F (Function.update (R S s v u) i a)
      have hh (s v u x y) :
          F (R (insert i S) (Function.update s (i,x) y) (Function.update v i x) u) =
            G s v u (L.atIndex x y) := by
        unfold G
        congr 1
        funext j
        by_cases h : j = i
        · subst j;simp [R]
        simp [R,h]
      have ht (s v u a) : F (R S s v (Function.update u i a)) = G s v u a := by
        unfold G
        congr 1
        funext j
        by_cases h : j = i
        · subst j;simp [R,hi]
        simp [R,h]
      have hu (s v) : E₀ (fun u => F (R S s v u)) = E₀ fun u => E₀ (G s v u) := by
        rw [replaceE i]
        simp only [ht]
      rw [← ih,commuteE,commuteE (fun s v => E₀ fun u => F (R S s v u))]
      rw [replaceE i]
      refine congrArg E₀ (funext fun v => ?_)
      let H := fun x s => E₀ fun u => F (R (insert i S) s (Function.update v i x) u)
      have hs (x) : E₀ (H x) = E₀ fun s => E₀ fun u => E₀ fun y => G s v u (L.atIndex x y) := by
        rw [replaceE (i,x)]
        refine congrArg E₀ (funext fun s => ?_)
        unfold H
        rw [commuteE]
        simp only [hh]
      change E₀ (fun x => E₀ (H x)) = _
      simp_rw [hs]
      rw [commuteE]
      refine congrArg E₀ (funext fun s => ?_)
      rw [commuteE,hu]
      exact congrArg E₀ (funext fun u => L.uniform (G s v u))
  unfold selectWord
  simpa only [R,mem_univ,ite_true,constE] using step univ

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
