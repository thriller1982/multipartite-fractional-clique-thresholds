module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

structure Graph (r n : ℕ) where
  adj : Fin r → Fin n → Fin r → Fin n → Bool
  symm : ∀ i x j y, adj i x j y = adj j y i x
  within : ∀ i x y, adj i x i y = false

abbrev Word (r n : ℕ) := Fin r → Fin n
def deg (G : Graph r n) (i : Fin r) (x : Fin n) (j : Fin r) :=
  ∑ y : Fin n, if G.adj i x j y then (1 : ℕ) else 0

def Balanced (G : Graph r n) :=
  ∀ i x j k, i ≠ j → i ≠ k → deg G i x j = deg G i x k

def FloorDeg (G : Graph r n) (d : ℕ) :=
  ∀ i x j, i ≠ j → d ≤ deg G i x j

def Clique (G : Graph r n) (t : Word r n) :=
  ∀ i j, i ≠ j → G.adj i (t i) j (t j) = true

def Decomposes (G : Graph r n) :=
  ∃ w : Word r n → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, w t ≠ 0 → Clique G t) ∧
    ∀ i x j y, G.adj i x j y = true →
      (∑ t : Word r n, if t i = x ∧ t j = y then w t else 0) = (1:ℝ)

def Bad (r n d : ℕ) :=
  ∃ G : Graph r n, Balanced G ∧ FloorDeg G d ∧ ¬Decomposes G

def choices (r n : ℕ) := insert 0 ((range (n+1)).filter (Bad r n))
def A (r n : ℕ) := (choices r n).max' ⟨0,mem_insert_self _ _⟩
def ratio (r n : ℕ) : ℝ := (A r n : ℝ)/n

def Admissible (r : ℕ) (c : ℝ) :=
  c ∈ Set.Icc (0:ℝ) 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Graph r n,
    Balanced G → (∀ i x j, i ≠ j → (c+ε)*n ≤ (deg G i x j : ℝ)) → Decomposes G

def threshold (r : ℕ) : ℝ := sInf {c | Admissible r c}
def gap (r m : ℕ) := threshold r - ratio r m
def E (m : ℕ) := sSup {z | ∃ r, 3 ≤ r ∧ z = gap r m}

def UniformBoundedGap : Prop := ∃ C : ℝ, 0 < C ∧ ∀ r m : ℕ, 3 ≤ r → 2 ≤ m →
  0 ≤ (m:ℝ)*threshold r-A r m ∧ (m:ℝ)*threshold r-A r m ≤ C

def FiniteBoundedGap : Prop := ∃ C : ℝ, 0 < C ∧ ∀ r m n : ℕ, 3 ≤ r → 2 ≤ m → m ≤ n →
  (m:ℝ)/n*A r n-C ≤ A r m

theorem A_cases (r n : ℕ) : A r n = 0 ∨ (A r n ≤ n ∧ Bad r n (A r n)) := by
  have h : A r n ∈ choices r n := max'_mem _ _
  simpa [choices,Nat.lt_succ_iff] using h

theorem A_le (r n : ℕ) : A r n ≤ n := by
  rcases A_cases r n with h|h
  · rw [h]; omega
  · exact h.1

theorem le_A {d : ℕ} (hd : d ≤ n) (h : Bad r n d) : d ≤ A r n :=
  le_max' _ _ (by simp [choices,hd,h])

theorem ratioBounds (r n : ℕ) : 0 ≤ ratio r n ∧ ratio r n ≤ 1 := by
  unfold ratio
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
  by_cases hn : 0 < n
  · exact (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by exact_mod_cast A_le r n)
  · have : n = 0 := by omega
    simp [this]

theorem deg_le (G : Graph r n) (i x j) : deg G i x j ≤ n := by
  unfold deg
  simpa using (sum_le_sum (s := univ) (fun y => fun _ =>
    show (if G.adj i x j y then (1:ℕ) else 0) ≤ 1 by split <;> omega))

def inflate (G : Graph r n) (s : ℕ) : Graph r (n*s) where
  adj i x j y := G.adj i (finProdFinEquiv.symm x).1 j (finProdFinEquiv.symm y).1
  symm _ _ _ _ := G.symm _ _ _ _
  within _ _ _ := G.within _ _ _

theorem inflateDegree (G : Graph r n) (s : ℕ) (i x j) :
    deg (inflate G s) i x j = s * deg G i (finProdFinEquiv.symm x).1 j := by
  unfold deg
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin s ≃ _),Fintype.sum_prod_type]
  simp only [inflate,Equiv.symm_apply_apply,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_sum]


theorem deflate (G : Graph r n) {s : ℕ} (hs : 0 < s) (h : Decomposes (inflate G s)) :
    Decomposes G := by
  obtain ⟨w,hw,hc,he⟩ := h
  let π := fun (t : Word r (n*s)) i => (finProdFinEquiv.symm (t i)).1
  let v := fun a : Word r n => ∑ t, if π t = a then w t else 0
  have hp : 0 < (s:ℝ)*s := mul_pos (by exact_mod_cast hs) (by exact_mod_cast hs)
  refine ⟨fun a => v a / (s*s : ℝ),fun a => div_nonneg
    (sum_nonneg fun t _ => by split; exact hw t; exact le_rfl) hp.le,?_,?_⟩
  · intro a ha
    by_contra hbad
    apply ha
    have hz : v a = 0 := by
      apply sum_eq_zero
      intro t _
      split
      next ht =>
        by_contra hn
        apply hbad
        rw [← ht]
        exact fun i j hij => hc t hn i j hij
      exact rfl
    simp [hz]
  · intro i x j y hij
    let q := fun (a : Word r n) => a i = x ∧ a j = y
    have aux (a : Word r n) :
        (if a i = x ∧ a j = y then v a / (s*s : ℝ) else 0) =
          (∑ t,if π t = a then (if q (π t) then w t else 0) else 0) * ((s:ℝ)*s)⁻¹ := by
      rw [← div_eq_mul_inv]
      by_cases hq : q a
      · rw [ite_eq_left hq]; congr 1
        apply sum_congr rfl; intro t _
        by_cases hh : π t = a <;> simp [hh,hq]
      · rw [ite_eq_right hq, sum_eq_zero, zero_div]
        intro t _
        by_cases hh : π t = a <;> simp [hh,hq]
    simp_rw [aux]
    rw [← sum_mul,sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    let B := fun (b : Fin s × Fin s) (t : Word r (n*s)) =>
      if t i = finProdFinEquiv (x,b.1) ∧ t j = finProdFinEquiv (y,b.2) then w t else 0
    have hB (b : Fin s × Fin s) : ∑ t,B b t = 1 :=
      he i (finProdFinEquiv (x,b.1)) j (finProdFinEquiv (y,b.2))
        (by simp only [inflate,Equiv.symm_apply_apply]; exact hij)
    have ht (t : Word r (n*s)) : (if q (π t) then w t else 0) = ∑ b,B b t := by
      let a : Fin n × Fin s := finProdFinEquiv.symm (t i)
      let c : Fin n × Fin s := finProdFinEquiv.symm (t j)
      rw [sum_eq_single_of_mem (a.2,c.2) (mem_univ _)]
      · simp only [B,← Equiv.symm_apply_eq]
        simp [q,π,a,c]
      · rintro ⟨b,d⟩ _ hn
        unfold B; split
        next hh =>
          exfalso
          apply hn
          apply Prod.ext
          · exact (congrArg Prod.snd ((Equiv.symm_apply_eq _).mpr hh.1)).symm
          · exact (congrArg Prod.snd ((Equiv.symm_apply_eq _).mpr hh.2)).symm
        exact rfl
    simp_rw [ht]
    rw [sum_comm]; simp_rw [hB]
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,mul_one,mul_inv_cancel₀ hp.ne']

theorem A_inflate (r n s : ℕ) (hs : 0 < s) : s*A r n ≤ A r (n*s) := by
  rcases A_cases r n with hh|⟨ha,G,hb,hf,hn⟩
  · simp [hh]
  refine le_A ((Nat.mul_le_mul_left s ha).trans_eq (Nat.mul_comm _ _))
    ⟨inflate G s,?_,?_,fun h => hn (deflate G hs h)⟩
  · intro i x j k hij hik
    rw [inflateDegree,inflateDegree,hb i _ j k hij hik]
  · intro i x j hij
    rw [inflateDegree]; exact Nat.mul_le_mul_left _ (hf i _ j hij)


theorem inflateRatio (r n s : ℕ) (hs : 0 < s) : ratio r n ≤ ratio r (n*s) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  unfold ratio; rw [Nat.cast_mul,le_div_iff₀ (mul_pos hn' hs'),← mul_assoc,div_mul_cancel₀ _ hn'.ne',mul_comm]
  exact_mod_cast A_inflate r n s hs

theorem frequentBound {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ratio r m ≤ c+ε) (n : ℕ) : ratio r n ≤ c := by
  by_cases hn : n = 0
  · simpa [hn,ratio] using hc
  by_contra! hbad
  obtain ⟨a,ha⟩ := eventually_atTop.mp (h ((ratio r n-c)/2) (by linarith))
  have hx : a ≤ n*(a+1) := by simpa using
    ((Nat.le_succ a).trans (Nat.le_mul_of_pos_left (a+1) (Nat.pos_of_ne_zero hn)))
  linarith [inflateRatio r n (a+1) (by omega),ha _ hx]

theorem admissible_iff (hr : 3 ≤ r) (c : ℝ) :
    Admissible r c ↔ c ∈ Set.Icc (0:ℝ) 1 ∧ ∀ n,ratio r n ≤ c := by
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,frequentBound hc.1 ?_⟩
    intro ε hε
    filter_upwards [h ε hε,eventually_ge_atTop 1] with n hh hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hn').mpr
    rcases A_cases r n with hz|⟨_,G,hb,hf,hd⟩
    · rw [hz,Nat.cast_zero]; exact mul_nonneg (add_nonneg hc.1 hε.le) hn'.le
    by_contra! hx
    apply hd (hh G hb _)
    intro i x j hij
    exact hx.le.trans (by exact_mod_cast hf i x j hij)
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun ε hε => ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro G hb hf
    by_contra hbad
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    let U := (univ : Finset (Fin r × Fin n × Fin r)).filter (fun a => a.1 ≠ a.2.2)
    have hu : U.Nonempty := ⟨(⟨0,by omega⟩,⟨0,by omega⟩,⟨1,by omega⟩),by simp [U,Fin.ext_iff]⟩
    obtain ⟨⟨i,x,j⟩,hij,hmin⟩ := exists_min_image U (fun a => deg G a.1 a.2.1 a.2.2) hu
    have hA : deg G i x j ≤ A r n := le_A (deg_le G i x j)
      ⟨G,hb,fun i' x' j' hij' => hmin (i',x',j') (by simp [U,hij']),hbad⟩
    have hd := hf i x j (mem_filter.mp hij).2
    have h1 := (div_le_iff₀ hn').mp (h n)
    nlinarith [show (deg G i x j : ℝ) ≤ A r n by exact_mod_cast hA]

#print axioms admissible_iff
#print axioms A_inflate
end
end
end Multipartite
