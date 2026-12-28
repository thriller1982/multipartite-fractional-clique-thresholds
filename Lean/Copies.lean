module
public import PushMass
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer

def labels (hn : 0 < n) (m : ℕ) (x : Fin m) : Fin n := ⟨x.val%n,Nat.mod_lt _ hn⟩
def count (f : Fin m → Fin n) (x : Fin n) : ℝ :=
  ((univ.filter fun a => f a = x).card:ℝ)
def freq (f : Fin m → Fin n) (x : Fin n) := count f x*n/m

theorem labelBound (hn : 0 < n) (m : ℕ) (x : Fin n) :
    ((m/n : ℕ):ℝ) ≤ count (labels hn m) x ∧
    count (labels hn m) x ≤ ((m/n : ℕ):ℝ)+1 := by
  let s := univ.filter fun a => labels hn m a = x
  have hi : s.card ≤ m/n+1 := by
    rw [← card_range (m/n+1)]
    apply card_le_card_of_injOn (fun y => y.val/n)
    · intro y _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right y.isLt.le))
    · intro y hy z hz he
      change y.val/n = z.val/n at he
      have he' : y.val%n = z.val%n := congrArg Fin.val
        ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
      exact Fin.ext ((Nat.mod_add_div y.val n).symm.trans (by rw [he,he',Nat.mod_add_div]))
  let g (i : Fin (m/n)) : Fin m := ⟨x.val+n*i.val,by
    have h1 := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ] at h1
    have h2 := Nat.mul_div_le m n
    omega⟩
  have lo : m/n ≤ s.card := by
    rw [← Fintype.card_fin (m/n),← card_univ]
    apply card_le_card_of_injOn g
    · intro i _
      refine mem_filter.mpr ⟨mem_univ _,Fin.ext ?_⟩
      change (x.val+n*i.val)%n = _
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt]
    · intro i _ j _ h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel (congrArg Fin.val h)))
  unfold count
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem freqBound (hn : 0 < n) (hm : 0 < m) (x : Fin n) :
    |freq (labels hn m) x-1| ≤ (n:ℝ)/m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h1,h2⟩ := labelBound hn m x
  have hl : ((m/n:ℕ):ℝ)*n ≤ m := by exact_mod_cast Nat.div_mul_le_self m n
  have hu : (m:ℝ) < (((m/n:ℕ):ℝ)+1)*n := by
    exact_mod_cast (show m < (m/n+1)*n by
      rw [Nat.add_mul,one_mul,Nat.mul_comm (m/n)];have := Nat.mod_add_div m n; have := Nat.mod_lt m hn; omega)
  unfold freq
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

theorem countSum (f : Fin m → Fin n) (u : Fin n → ℝ) :
    ∑ y,u (f y) = ∑ x,count f x * u x := by
  have eq (x) : count f x * u x = ∑ y,if f y = x then u x else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
  simp_rw [eq]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  simp

theorem pullAvg (T : Table r n) (hn : 0 < n) (hm : 0 < m) (i x j) :
    |avg T i (labels hn m x) j - avg (resample T (fun _ => labels hn m)) i x j| ≤
      (n:ℝ)/m := by
  let f := labels hn m
  let u := T.val i (f x) j
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : avg (resample T (fun _ => labels hn m)) i x j =
      Sample.mean (fun y => freq f y * u y) := by
    change (∑ y,u (f y))/(m:ℝ) = (∑ y,freq f y * u y)/(n:ℝ)
    rw [countSum]
    simp only [freq,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro y _
    field_simp
  rw [eq,abs_sub_comm]
  change |Sample.mean _ - Sample.mean u| ≤ _
  rw [← Sample.sub]
  refine (Sample.absMean _).trans ((Sample.mono ?_).trans_eq (Sample.const hn ((n:ℝ)/m)))
  intro y
  rw [← sub_one_mul,abs_mul,abs_of_nonneg (show 0 ≤ u y from (T.bounds _ _ _ _).1)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (T.bounds i (f x) j y).2).trans (freqBound hn hm y)

theorem fiberSum (f : Fin m → Fin n) (x : Fin n) (a : ℝ) :
    (∑ i,if f i = x then a else 0) = count f x * a := by
  rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

theorem fiberPair (f : Fin m → Fin n) (x y : Fin n) (a : ℝ) :
    (∑ i,∑ j,if f i = x ∧ f j = y then a else 0) = count f x * (count f y * a) := by
  simp_rw [ite_and,sum_ite_irrel,fiberSum,sum_const_zero,fiberSum]

end Transfer
end
end
end Multipartite
