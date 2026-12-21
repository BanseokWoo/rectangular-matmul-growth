import R3ThreeTenths

/-! Coefficient checks for the statement of Theorem 1.1. -/
namespace Sanity

noncomputable section

variable {m n w r : ℕ}

def frob (a b : ℕ) (M : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2)

section
variable (A : Fin r → Matrix (Fin m) (Fin n) ℝ)
  (B : Fin r → Matrix (Fin n) (Fin w) ℝ)
  (C : Fin r → Matrix (Fin m) (Fin w) ℝ)

def residual (s t : Fin w) (x y : Fin m × Fin n) : ℝ :=
  (∑ ν : Fin r, A ν y.1 y.2 * B ν x.2 t * C ν x.1 s)
    - (if x = y ∧ s = t then (1 : ℝ) else 0)

def e : ℝ :=
  ∑ s : Fin w, ∑ t : Fin w, ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n,
    (residual A B C s t x y) ^ 2

def g : ℝ :=
  ∑ ν : Fin r, frob m n (A ν) * frob n w (B ν) * frob m w (C ν)

end

/-- The coefficient k equals 10000 times the fourth power of the paper constant. -/
def statement (k : ℝ) : Prop :=
  ∀ (m n w r : ℕ), 2 ≤ w → w ≤ m → w ≤ n → m * n ≤ r →
    ∀ (A : Fin r → Matrix (Fin m) (Fin n) ℝ)
      (B : Fin r → Matrix (Fin n) (Fin w) ℝ)
      (C : Fin r → Matrix (Fin m) (Fin w) ℝ),
      let d : ℝ := (m : ℝ) * (n : ℝ)
      16 * e A B C ≤ d * (w : ℝ) →
      k * d ^ 5 * (w : ℝ) ^ 6 ≤
        (10000 : ℝ) * (d + ((r : ℝ) - d) * (w : ℝ) ^ 2 + (w : ℝ) * e A B C) *
          g A B C ^ 4

/-- Unfolding our helpers recovers all the original local definitions at once. -/
theorem statement_eq : statement 81 = R3ThreeTenths.target_prop := rfl

theorem paper_constant :
    statement (10000 * ((3 : ℝ) / 10) ^ 4) = R3ThreeTenths.target_prop := by
  rw [show 10000 * ((3 : ℝ) / 10) ^ 4 = 81 by norm_num]
  exact statement_eq

abbrev Key (m n w : ℕ) := (Fin m × Fin n) × Fin w

def basis {a b : ℕ} (i : Fin a) (j : Fin b) : Matrix (Fin a) (Fin b) ℝ :=
  fun u v => if u = i then if v = j then 1 else 0 else 0

def left (f : Fin r → Key m n w) (ν : Fin r) := basis (f ν).1.1 (f ν).1.2
def right (f : Fin r → Key m n w) (ν : Fin r) := basis (f ν).1.2 (f ν).2
def out (f : Fin r → Key m n w) (ν : Fin r) := basis (f ν).1.1 (f ν).2

theorem frob_basis {a b : ℕ} (i : Fin a) (j : Fin b) : frob a b (basis i j) = 1 := by
  simp [frob, basis, ite_pow, Finset.sum_ite_irrel]

theorem entry (f : Fin r → Key m n w) (ν : Fin r) (s t : Fin w)
    (x y : Fin m × Fin n) :
    left f ν y.1 y.2 * right f ν x.2 t * out f ν x.1 s =
      if x = y ∧ s = t then (if f ν = (x, s) then (1 : ℝ) else 0) else 0 := by
  simp only [left, right, out, basis, Prod.ext_iff]
  grind

theorem residual_basis (f : Fin r → Key m n w) (hf : Function.Injective f)
    (s t : Fin w) (x y : Fin m × Fin n) :
    residual (left f) (right f) (out f) s t x y =
      if x = y ∧ s = t then (if (x, s) ∈ Set.range f then 0 else -1) else 0 := by
  unfold residual
  simp_rw [entry]
  by_cases h : x = y ∧ s = t
  · by_cases hx : (x, s) ∈ Set.range f
    · obtain ⟨ν, hν⟩ := hx
      simp only [if_pos h, if_pos (show (x, s) ∈ Set.range f from ⟨ν, hν⟩)]
      rw [← hν]
      simp [hf.eq_iff]
    · have hn : ∀ ν, f ν ≠ (x, s) := fun ν hk => hx ⟨ν, hk⟩
      simp only [if_pos h, if_neg hx, if_neg (hn _), Finset.sum_const_zero, zero_sub]
  · simp only [if_neg h, Finset.sum_const_zero, sub_zero]

def allKeys (m n w : ℕ) : Fin (m * n * w) ≃ Key m n w :=
  (Fintype.equivFinOfCardEq (by simp [Key])).symm

theorem classical_e (m n w : ℕ) :
    e (left (allKeys m n w)) (right (allKeys m n w)) (out (allKeys m n w)) = 0 := by
  simp [e, residual_basis _ (allKeys m n w).injective,
    Set.range_eq_univ.mpr (allKeys m n w).surjective]

theorem classical_g (m n w : ℕ) :
    g (left (allKeys m n w)) (right (allKeys m n w)) (out (allKeys m n w)) =
      (m : ℝ) * n * w := by
  simp [g, left, right, out, frob_basis]

/-- Remove one arbitrary triple, with no zero padding. -/
def otherKeys (q : Key m n w) : Fin (m * n * w - 1) ≃ {p : Key m n w // p ≠ q} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun p => p = q)]
    simp [Key])).symm

def skipKey (q : Key m n w) (i : Fin (m * n * w - 1)) : Key m n w := (otherKeys q i).val

theorem missing_e (q : Key m n w) :
    e (left (skipKey q)) (right (skipKey q)) (out (skipKey q)) = 1 := by
  have inj : Function.Injective (skipKey q) :=
    Subtype.val_injective.comp (otherKeys q).injective
  have mem (p : Key m n w) : p ∈ Set.range (skipKey q) ↔ p ≠ q := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (otherKeys q i).property
    · intro h
      exact ⟨(otherKeys q).symm ⟨p, h⟩, by simp [skipKey]⟩
  have single (s t : Fin w) (x y : Fin m × Fin n) :
      residual (left (skipKey q)) (right (skipKey q)) (out (skipKey q)) s t x y ^ 2 =
        if s = q.2 then if t = q.2 then if x = q.1 then
          if y = q.1 then (1 : ℝ) else 0 else 0 else 0 else 0 := by
    simp only [residual_basis _ inj, mem]
    rcases q with ⟨p, h⟩
    grind
  simp [e, single, Finset.sum_ite_irrel]

theorem classical_assumptions (m n w : ℕ) (hw : 2 ≤ w) (hm : w ≤ m) (hn : w ≤ n) :
    2 ≤ w ∧ w ≤ m ∧ w ≤ n ∧ m * n ≤ m * n * w ∧
    16 * e (left (allKeys m n w)) (right (allKeys m n w)) (out (allKeys m n w)) ≤
      (m : ℝ) * n * w := by
  refine ⟨hw, hm, hn, Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  rw [classical_e, mul_zero]
  positivity

/- For m = n = w = 2 the classical formula has d = 4, r = g = 8 and e = 0.
   The paper inequality becomes 8 ≥ 8 c (5/4)^(-1/4). For c ≥ 0 this
   requires c^4 ≤ 5/4. Choose c = 2, so k = 10000 * 2^4 = 160000. -/
theorem mutation_false : ¬ statement (10000 * (2 : ℝ) ^ 4) := by
  intro h
  obtain ⟨hw, hm, hn, hr, he⟩ := classical_assumptions 2 2 2 le_rfl le_rfl le_rfl
  have bad := h 2 2 2 (2 * 2 * 2) hw hm hn hr _ _ _ he
  rw [classical_e, classical_g] at bad
  norm_num at bad

/- Volker Strassen, Gaussian elimination is not optimal, Numer. Math. 13
   (1969), pp. 354–355, products I–VII and the four recombinations,
   https://doi.org/10.1007/BF02165411. Rows and columns start at zero here. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def strassenA : Fin 7 → M2 :=
  ![!![1, 0; 0, 1], !![0, 0; 1, 1], !![1, 0; 0, 0], !![0, 0; 0, 1],
    !![1, 1; 0, 0], !![-1, 0; 1, 0], !![0, 1; 0, -1]]

def strassenB : Fin 7 → M2 :=
  ![!![1, 0; 0, 1], !![1, 0; 0, 0], !![0, 1; 0, -1], !![-1, 0; 1, 0],
    !![0, 0; 0, 1], !![1, 1; 0, 0], !![0, 0; 1, 1]]

def strassenC : Fin 7 → M2 :=
  ![!![1, 0; 0, 1], !![0, 0; 1, -1], !![0, 1; 0, 1], !![1, 0; 1, 0],
    !![-1, 1; 0, 0], !![0, 0; 0, 1], !![1, 0; 0, 0]]

set_option maxHeartbeats 4000000 in
theorem strassen_entry (s t : Fin 2) (x y : Fin 2 × Fin 2) :
    residual strassenA strassenB strassenC s t x y = 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [residual, strassenA, strassenB, strassenC, Fin.sum_univ_succ, Prod.ext_iff]

theorem strassen_e : e strassenA strassenB strassenC = 0 := by
  simp [e, strassen_entry]

end
end Sanity
