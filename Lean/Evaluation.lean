module
public import Tight
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def evalJ (w : J r n → ℝ) (z : Word r n → ℝ) :=
  (n:ℝ)^(r-2) * ∑ u,w u*z u.val

def realizes (w : J r n → ℝ) (T : Table r n) :=
  ∀ i x j y,i ≠ j → marginalJ w i x j y = T.val i x j y

theorem evalWord {w : J r n → ℝ} {T : Table r n} (h : realizes w T) (c : Double r n → ℝ) :
    evalJ w (wordPrice c) = (n:ℝ)^(r-2) * ∑ b,c b*entry T b := by
  unfold evalJ
  congr 1
  simp only [wordPrice,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold entry
  rw [← h _ _ _ _ b.1.property.ne]
  unfold marginalJ
  rw [mul_sum]
  exact sum_congr rfl fun u _ => by simp [incidence,mul_ite,mul_comm]

theorem evalNone (hn : 0 < n) {w : J r n → ℝ} {T : Table r n} (h : realizes w T)
    (t : ℝ) (b : Double r n) : evalJ w (point t (none,b)) = entry T b := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold evalJ entry
  rw [← h _ _ _ _ b.1.property.ne,mul_sum]
  unfold marginalJ
  apply sum_congr rfl
  intro u _
  simp only [point]
  split <;> field_simp
  ring

theorem marginalRow {w : J r n → ℝ} {T : Table r n} (h : realizes w T)
    (i : Fin r) (x : Fin n) (j : Fin r) (hij : i ≠ j) :
    (∑ u : J r n,if u.val i = x then w u else 0) = ∑ y,T.val i x j y := by
  simp_rw [← fun y => h i x j y hij]
  unfold marginalJ
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (J r n)))]
  simp [ite_and]

theorem evalSome (hr : 3 ≤ r) (hn : 0 < n) {w : J r n → ℝ} {T : Table r n}
    (h : realizes w T) (t : ℝ) (b : Double r n) (i : Fin r) (x : Fin n)
    (j : Fin r) (hij : i ≠ j) : evalJ w (point t (some (i,x),b)) =
    (avg T i x j - t * entry T b)/(1-t) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold avg entry
  rw [← marginalRow h i x j hij,← h _ _ _ _ b.1.property.ne]
  unfold marginalJ evalJ
  simp only [div_eq_mul_inv,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [point,show r-1=r-2+1 by omega,pow_succ]
  split <;> split <;> simp only [div_eq_mul_inv,mul_inv] <;> field_simp <;> ring

theorem evalUniform (hr : 3 ≤ r) (hn : 0 < n) {w : J r n → ℝ} {T : Table r n}
    (h : realizes w T) (i j : Fin r) (hij : i ≠ j) :
    evalJ w (fun _ => (N r n:ℝ)⁻¹) = (∑ x,avg T i x j)/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (∑ u,w u) = ∑ x,∑ y,T.val i x j y := by
    simp_rw [← fun x => marginalRow h i x j hij]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (J r n)))]
    simp
  have hx : N r n = n^(r-2)*n^2 := by unfold N;rw [← pow_add,show r-2+2=r by omega]
  simp only [evalJ,← sum_mul,he,avg,div_eq_mul_inv,hx,Nat.cast_mul,Nat.cast_pow]
  field_simp

end Formula
end
end
end Multipartite
