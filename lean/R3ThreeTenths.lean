import R3

namespace R3ThreeTenths

def target_prop : Prop :=
  ∀ (m n w r : ℕ),
    2 ≤ w →
    w ≤ m →
    w ≤ n →
    m * n ≤ r →
    ∀ (A : Fin r → Matrix (Fin m) (Fin n) ℝ)
      (B : Fin r → Matrix (Fin n) (Fin w) ℝ)
      (C : Fin r → Matrix (Fin m) (Fin w) ℝ),
      let d : ℝ := (m : ℝ) * (n : ℝ)
      let frob (a b : ℕ) (M : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
        Real.sqrt (∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2)
      let residual (s t : Fin w) (x y : Fin m × Fin n) : ℝ :=
        (∑ ν : Fin r,
          A ν y.1 y.2 * B ν x.2 t * C ν x.1 s)
        - (if x = y ∧ s = t then (1 : ℝ) else 0)
      let e : ℝ :=
        ∑ s : Fin w, ∑ t : Fin w,
          ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n,
            (residual s t x y) ^ 2
      let g : ℝ :=
        ∑ ν : Fin r,
          frob m n (A ν) * frob n w (B ν) * frob m w (C ν)
      16 * e ≤ d * (w : ℝ) →
      81 * d ^ 5 * (w : ℝ) ^ 6 ≤
        (10000 : ℝ) *
          (d + ((r : ℝ) - d) * (w : ℝ) ^ 2 + (w : ℝ) * e) *
          g ^ 4

theorem auxB110000L4 : (
∀ (ι ρ τ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype τ] (M : Matrix ρ ι ℝ) (V : Matrix ι ρ ℝ) (L : τ → Matrix ι ρ ℝ), V * M = 1 → (∀ t : τ, L t * M = 0) → ∃ W : Submodule ℝ (ι → ℝ), (Fintype.card ι : ℝ) - (Fintype.card τ : ℝ) * ((Fintype.card ρ : ℝ) - (Fintype.card ι : ℝ)) ≤ (Module.finrank ℝ W : ℝ) ∧ ∀ y : ι → ℝ, y ∈ W → ∀ (t : τ) (ν : ρ), (∑ i : ι, y i * L t i ν) = 0
) :=
by
  classical
  intro ι ρ τ _ _ _ _ M V L hV hL
  let F := M.transpose.mulVecLin
  let K := LinearMap.ker F
  have hsurj : Function.Surjective F := by
    intro x
    refine ⟨V.transpose.mulVec x, ?_⟩
    change M.transpose.mulVec (V.transpose.mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hV, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hK : Fintype.card ι + Module.finrank ℝ K = Fintype.card ρ := by
    have h := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Module.finrank_pi] at h
    exact h
  have hmem (t : τ) (y : ι → ℝ) : (L t).transpose.mulVecLin y ∈ K := by
    apply LinearMap.mem_ker.mpr
    change M.transpose.mulVec ((L t).transpose.mulVec y) = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hL t, Matrix.transpose_zero,
      Matrix.zero_mulVec]
  let N : (ι → ℝ) →ₗ[ℝ] (τ → K) :=
    LinearMap.pi fun t => (L t).transpose.mulVecLin.codRestrict K (hmem t)
  refine ⟨LinearMap.ker N, ?_, ?_⟩
  · have hr := (LinearMap.range N).finrank_le
    rw [Module.finrank_pi_fintype] at hr
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hr
    have hn := N.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hn
    have hd : (Fintype.card ι : ℝ) ≤ (Fintype.card τ : ℝ) * (Module.finrank ℝ K : ℝ) +
        (Module.finrank ℝ (LinearMap.ker N) : ℝ) := by
      exact_mod_cast hn.ge.trans (Nat.add_le_add_right hr _)
    have he : (Fintype.card ι : ℝ) + (Module.finrank ℝ K : ℝ) = (Fintype.card ρ : ℝ) := by
      exact_mod_cast hK
    rw [← he, add_sub_cancel_left]
    linarith only [hd]
  · intro y hy t ν
    have hz : N y = 0 := LinearMap.mem_ker.mp hy
    have ht : (L t).transpose.mulVec y = 0 :=
      congrArg (fun z : K => z.val) (congrFun hz t)
    change (∑ i, y i * L t i ν) = 0
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      mul_comm] using congrFun ht ν

theorem auxB120000L1 : (
∀ (κ τ : Type) [Fintype κ] [Fintype τ] [DecidableEq τ] (B : Matrix κ τ ℝ), let k : ℝ := (Fintype.card τ : ℝ); let b : ℝ := ∑ j : κ, ∑ t : τ, (B j t) ^ 2; 0 < k → ∃ P : Matrix τ τ ℝ, let l : ℝ := ∑ s : τ, P s s; k ≤ 2 * l ∧ (∑ s : τ, ∑ t : τ, (P t s) ^ 2) ≤ l ∧ ∀ x : τ → ℝ, 4 * k * (∑ j : κ, (B.mulVec (P.mulVec x) j) ^ 2) ≤ b * (∑ t : τ, (x t) ^ 2)
) :=
by
  classical
  intro κ τ _ _ _ B k b hk
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hb.eq_or_lt with hz | hp
  · have hB : B = 0 := by
      ext j t
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Finset.sum_nonneg fun t _ => sq_nonneg (B j t))).mp hz.symm j
        (Finset.mem_univ j)
      have ht := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => sq_nonneg (B j t))).mp hj t (Finset.mem_univ t)
      exact sq_eq_zero_iff.mp ht
    refine ⟨1, ?_, ?_, ?_⟩
    · simp only [Matrix.one_apply, if_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      change k ≤ 2 * k
      linarith only [hk]
    · simp [Matrix.one_apply, ite_pow]
    · intro x
      simp [← hz, hB]
  let T : (τ → ℝ) →ₗ[ℝ] (τ → ℝ) :=
    b • LinearMap.id + k • (B.transpose.mulVecLin.comp B.mulVecLin)
  have hT (z v : τ → ℝ) :
      (∑ t, z t * T v t) = b * (∑ t, z t * v t) +
        k * (∑ j, B.mulVec z j * B.mulVec v j) := by
    change (∑ t, z t * (b * v t + k * B.transpose.mulVec (B.mulVec v) t)) = _
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
    · change (∑ t, z t * (k * ∑ j, B j t * B.mulVec v j)) =
        ∑ j, k * ((∑ t, B j t * z t) * B.mulVec v j)
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
  have hQ (v : τ → ℝ) :
      (∑ t, v t * T v t) = b * (∑ t, v t ^ 2) + k * (∑ j, B.mulVec v j ^ 2) := by
    simp only [hT, pow_two]
  have hlow (v : τ → ℝ) : b * (∑ t, v t ^ 2) ≤ ∑ t, v t * T v t := by
    rw [hQ]
    exact le_add_of_nonneg_right (mul_nonneg hk.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h := hlow v
    rw [hv] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    by_contra hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    change v t ≠ 0 at ht
    have hpos : 0 < ∑ i, v i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨t, Finset.mem_univ _, sq_pos_of_ne_zero ht⟩
    exact (not_le_of_gt (mul_pos hp hpos)) h
  let E := LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e (s : τ) : τ → ℝ := Pi.single s 1
  let P : Matrix τ τ ℝ := Matrix.of fun t s => E.symm (b • e s) t
  have hP (x : τ → ℝ) : T (P.mulVec x) = b • x := by
    have hex : (∑ s, x s • e s) = x := by
      funext t
      simp [e, Finset.sum_apply, Pi.single_apply, mul_ite]
    have he : P.mulVec x = ∑ s, x s • E.symm (b • e s) := by
      funext t
      simp [Matrix.mulVec, dotProduct, P, Finset.sum_apply, mul_comm]
    have hinv (s : τ) : T (E.symm (b • e s)) = b • e s := E.apply_symm_apply _
    rw [he, map_sum]
    calc
      _ = ∑ s, b • (x s • e s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [map_smul, hinv, smul_comm (x s) b]
      _ = b • x := by rw [← Finset.smul_sum, hex]
  have htest (x z : τ → ℝ) :
      (∑ t, z t * T (P.mulVec x) t) = b * (∑ t, z t * x t) := by
    rw [hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
  have hcomp (z v : τ → ℝ) :
      4 * (∑ t, z t * T v t) ≤ 4 * (∑ t, v t * T v t) + (∑ t, z t * T z t) := by
    have symm : (∑ t, v t * T z t) = ∑ t, z t * T v t := by
      simp only [hT, mul_comm]
    have h : 0 ≤ ∑ t, (v + v - z) t * T (v + v - z) t :=
      (mul_nonneg hp.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hlow _)
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, mul_sub,
      mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
    linarith only [symm, h]
  have hcol (s t : τ) : P.mulVec (e s) t = P t s := by
    simp [e, Matrix.mulVec_single]
  have hdiag (s : τ) : (∑ t, P.mulVec (e s) t * T (P.mulVec (e s)) t) = b * P s s := by
    rw [htest]
    simp only [hcol]
    simp [e, Pi.single_apply, mul_ite]
  refine ⟨P, ?_, ?_, ?_⟩
  · have hd (s : τ) : 3 * b ≤ 4 * b * P s s + k * (∑ j, B j s ^ 2) := by
      have h := hcomp (e s) (P.mulVec (e s))
      rw [hdiag, htest, hQ] at h
      have he : (∑ t, e s t ^ 2) = 1 := by simp [e, Pi.single_apply, ite_pow]
      have he' : (∑ t, e s t * e s t) = 1 := by simpa only [pow_two] using he
      rw [he, he'] at h
      simp only [e, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h
      linarith only [h]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hd s)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (f := fun s j => B j s ^ 2)] at h
    change k * (3 * b) ≤ 4 * b * (∑ s, P s s) + k * b at h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h]
  · apply Finset.sum_le_sum
    intro s _
    apply le_of_mul_le_mul_left _ hp
    have h := hlow (P.mulVec (e s))
    rw [hdiag] at h
    simpa only [hcol] using h
  · intro x
    let v := P.mulVec x
    have h := htest x v
    change (∑ t, v t * T v t) = b * (∑ t, v t * x t) at h
    rw [hQ] at h
    have hs : (∑ t, (4 * (v t * x t) - 4 * v t ^ 2)) ≤ ∑ t, x t ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      linarith only [sq_nonneg (2 * v t - x t)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    change 4 * k * (∑ j, B.mulVec v j ^ 2) ≤ _
    linarith only [h, mul_le_mul_of_nonneg_left hs hp.le]

theorem auxB130000L1 : (
∀ (ι κ τ : Type) [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ] (B : Matrix κ τ ℝ) (C : Matrix ι τ ℝ) (a v : ι × κ → ℝ) (z : τ × τ → ι × κ → ℝ), let k : ℝ := (Fintype.card τ : ℝ); let u (x : ι × κ) : ℝ := ∑ s : τ, B x.2 s * C x.1 s; let h : ℝ := ∑ x : ι × κ, v x * u x; 0 < k → (∑ x : ι × κ, (v x) ^ 2) + (∑ p : τ × τ, ∑ x : ι × κ, (z p x) ^ 2) ≤ (∑ x : ι × κ, (a x) ^ 2) → (∀ s t : τ, (∑ x : ι × κ, z (s, t) x * u x) = 2 * k * (∑ x : ι × κ, v x * (B x.2 t * C x.1 s)) - 2 * (if s = t then h else 0)) → 4 * Real.sqrt k * h ≤ 5 * (Real.sqrt (∑ x : ι × κ, (a x) ^ 2) * Real.sqrt (∑ j : κ, ∑ t : τ, (B j t) ^ 2) * Real.sqrt (∑ i : ι, ∑ s : τ, (C i s) ^ 2))
) :=
by
  classical
  intro ι κ τ _ _ _ _ B C a v z k u h hk hbudget hz
  let A := ∑ x, a x ^ 2
  let V := ∑ x, v x ^ 2
  let Z := ∑ p, ∑ x, z p x ^ 2
  let b := ∑ j, ∑ t, B j t ^ 2
  let c := ∑ i, ∑ s, C i s ^ 2
  change V + Z ≤ A at hbudget
  change 4 * Real.sqrt k * h ≤ 5 * (Real.sqrt A * Real.sqrt b * Real.sqrt c)
  have hA : 0 ≤ A := by unfold A; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨P, htr, hf, hP⟩ := auxB120000L1 κ τ B hk
  let l := ∑ s, P s s
  change k ≤ 2 * l at htr
  have hl : 0 < l := by linarith only [hk, htr]
  let D (x : ι × κ) := B.mulVec (P.mulVec (C x.1)) x.2
  have hD : 4 * k * (∑ x, D x ^ 2) ≤ b * c := by
    unfold c
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hP (C i)
  let X := ∑ x, v x * D x
  have hX : 4 * k * X ^ 2 ≤ V * (b * c) := by
    calc
      _ ≤ 4 * k * (V * ∑ x, D x ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v D)
          (by positivity)
      _ = V * (4 * k * ∑ x, D x ^ 2) := mul_left_comm _ _ _
      _ ≤ V * (b * c) := mul_le_mul_of_nonneg_left hD hV
  have hmain : (∑ s, ∑ t, P t s * (∑ x : ι × κ, v x * (B x.2 t * C x.1 s))) = X := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    have hswap (t : τ) :
        (∑ s, ∑ x : ι × κ, P t s * (v x * (B x.2 t * C x.1 s))) =
        ∑ x : ι × κ, ∑ s, P t s * (v x * (B x.2 t * C x.1 s)) := Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    unfold X D
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun s _ => by ring
  have hu : (∑ x, u x ^ 2) ≤ b * c := by
    unfold b c
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B j) (C i)
  let R (p : τ × τ) := ∑ x, z p x * u x
  have hR : (∑ p, R p ^ 2) ≤ Z * (b * c) := by
    unfold Z
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z p) u).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  let Y := ∑ p : τ × τ, P p.2 p.1 * R p
  have hY : Y ^ 2 ≤ l * (Z * (b * c)) := by
    have hp : (∑ p : τ × τ, P p.2 p.1 ^ 2) ≤ l := by
      rw [Fintype.sum_prod_type]
      exact hf
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : τ × τ => P p.2 p.1) R).trans
      (mul_le_mul hp hR (by positivity) hl.le)
  have he : Y = 2 * k * X - 2 * (l * h) := by
    unfold Y
    rw [Fintype.sum_prod_type]
    simp only [R, hz, mul_sub, mul_left_comm (P _ _) (2 * k),
      mul_left_comm (P _ _) (2 : ℝ), Finset.sum_sub_distrib, ← Finset.mul_sum, hmain]
    simp [mul_ite, ← Finset.sum_mul, l]
  have hx : (2 * k * X) ^ 2 ≤ 2 * l * (V * (b * c)) := by
    linarith only [mul_le_mul_of_nonneg_left hX hk.le,
      mul_le_mul_of_nonneg_right htr (show 0 ≤ V * (b * c) by positivity)]
  have hh : 4 * l * h ^ 2 ≤ 3 * A * b * c := by
    apply le_of_mul_le_mul_left _ hl
    rw [he] at hY
    linarith only [hx, hY, sq_nonneg (2 * k * X + 2 * (2 * k * X - 2 * (l * h))),
      mul_le_mul_of_nonneg_left hbudget (show 0 ≤ l * b * c by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hA, Real.sq_sqrt hb, Real.sq_sqrt hc]
  linarith only [hh, mul_le_mul_of_nonneg_right htr (sq_nonneg h),
    show 0 ≤ A * b * c by positivity]

theorem auxB130000L2 : (
∀ (ι ρ σ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype σ] [DecidableEq σ] (M : Matrix ρ ι ℝ) (D : Matrix ι ρ ℝ) (L : σ → Matrix ι ρ ℝ) (k : ℝ), let d : ℝ := (Fintype.card ι : ℝ); let q : ℝ := (Fintype.card σ : ℝ); let E (i j : ι) : ℝ := (D * M) i j - (if i = j then k else 0); ∃ N : Matrix ι ι ℝ, k ^ 2 * (d - q * ((Fintype.card ρ : ℝ) - d) - (∑ i : ι, N i i)) ≤ (∑ p : σ, ∑ i : ι, ∑ j : ι, ((L p * M) i j) ^ 2) + q * (∑ i : ι, ∑ j : ι, (E i j) ^ 2) ∧ (∑ i : ι, ∑ j : ι, (N i j) ^ 2) ≤ d ∧ ∀ x : ι → ℝ, ∃ z : σ → ι → ℝ, (∑ i : ι, (N.mulVec x i) ^ 2) + (∑ p : σ, ∑ i : ι, (z p i) ^ 2) ≤ (∑ i : ι, (x i) ^ 2) ∧ ∀ (p : σ) (ν : ρ), (∑ i : ι, z p i * D i ν) = ∑ i : ι, N.mulVec x i * L p i ν
) :=
by
  classical
  intro ι ρ σ _ _ _ _ _ M D L k d q E
  let Ω := ι ⊕ (σ × ι)
  let K (p : σ) : Matrix Ω ρ ℝ := Matrix.of fun a ν =>
    Sum.elim (fun i => L p i ν) (fun b => if b.1 = p then -D b.2 ν else 0) a
  have hex (α : Type) [Fintype α] [DecidableEq α] (B : σ → Matrix α ρ ℝ) :
      ∃ W : Submodule ℝ (α → ℝ),
        (Fintype.card α : ℝ) - q * (Fintype.card ρ : ℝ) ≤ (Module.finrank ℝ W : ℝ) ∧
        ∀ y ∈ W, ∀ p ν, (∑ i, y i * B p i ν) = 0 := by
    let A : Matrix (α ⊕ ρ) α ℝ := Matrix.of (Sum.elim (1 : Matrix α α ℝ) (fun _ => 0))
    let V : Matrix α (α ⊕ ρ) ℝ := A.transpose
    let T (p : σ) : Matrix α (α ⊕ ρ) ℝ :=
      Matrix.of fun i => Sum.elim (fun _ => 0) (B p i)
    have hAl (a i : α) : A (Sum.inl a) i = if a = i then 1 else 0 := by
      change (1 : Matrix α α ℝ) a i = _
      rw [Matrix.one_apply]
    have hAr (ν : ρ) (i : α) : A (Sum.inr ν) i = 0 := rfl
    have hV : V * A = 1 := by
      ext i j
      simp [V, hAl, hAr, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
    have hT (p : σ) : T p * A = 0 := by
      ext i j
      simp [T, hAr, Matrix.mul_apply, Fintype.sum_sum_type]
    obtain ⟨W, hw, hz⟩ := auxB110000L4 α (α ⊕ ρ) σ A V T hV hT
    refine ⟨W, ?_, fun y hy p ν => hz y hy p (Sum.inr ν)⟩
    simpa only [Fintype.card_sum, Nat.cast_add, add_sub_cancel_left, q] using hw
  obtain ⟨W, hdim, hz⟩ := hex Ω K
  obtain ⟨P, hsym, hmem, hfix, hnorm, htr, _⟩ := Candidate.auxB121000L2 Ω W
  have hrow (a : Ω) : P a ∈ W := by
    have he : P.mulVec (Pi.single a 1) = P a := by
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      funext b
      exact hsym b a
    rw [← he]
    exact hmem _
  have hdiag (a : Ω) : (∑ b, P b a ^ 2) = P a a := by
    have h := congrFun (hfix _ (hrow a)) a
    change (∑ b, P a b * P a b) = P a a at h
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => by rw [hsym b a, pow_two]
  have hPK (p : σ) : P * K p = 0 := by
    ext a ν
    exact hz _ (hrow a) p ν
  let N : Matrix ι ι ℝ := Matrix.of fun i j => P (.inl i) (.inl j)
  have hvec (x : ι → ℝ) : ∃ z : σ → ι → ℝ,
      (∑ i, (N.mulVec x i) ^ 2) + (∑ p, ∑ i, (z p i) ^ 2) ≤ (∑ i, (x i) ^ 2) ∧
      ∀ p ν, (∑ i, z p i * D i ν) = ∑ i, N.mulVec x i * L p i ν := by
    let u : Ω → ℝ := Sum.elim x (fun _ => 0)
    let y := P.mulVec u
    have hy (i : ι) : y (.inl i) = N.mulVec x i := by
      simp [y, u, N, Matrix.mulVec, dotProduct, Ω, Fintype.sum_sum_type]
    refine ⟨fun p i => y (.inr (p,i)), ?_, ?_⟩
    · have h : (∑ a : ι ⊕ (σ × ι), y a ^ 2) ≤ ∑ a : ι ⊕ (σ × ι), u a ^ 2 :=
        hnorm u
      simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, hy, u] using h
    · intro p ν
      have h : (∑ a : ι ⊕ (σ × ι), y a * K p a ν) = 0 := hz y (hmem u) p ν
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm] at h
      simp [K, hy, mul_ite] at h
      linarith only [h]
  refine ⟨N, ?_, ?_, hvec⟩
  · have hcol (p : σ) (j : ι) :
        k ^ 2 * P (.inr (p,j)) (.inr (p,j)) ≤
          (∑ i, (L p * M) i j ^ 2) + ∑ i, E i j ^ 2 := by
      let a : Ω := .inr (p,j)
      let v : Ω → ℝ := fun b => (K p * M) b j
      let r := v + Pi.single a k
      have hv : P.mulVec v = 0 := by
        funext b
        change (P * (K p * M)) b j = 0
        rw [← Matrix.mul_assoc, hPK, Matrix.zero_mul]
        rfl
      have hr (b : Ω) : P.mulVec r b = k * P b a := by
        simp [r, Matrix.mulVec_add, hv, Matrix.mulVec_single]
      have he (b : σ) (i : ι) :
          r (.inr (b,i)) ^ 2 = if b = p then E i j ^ 2 else 0 := by
        by_cases hb : b = p
        · subst b
          simp [r, v, a, K, E, Matrix.mul_apply, Pi.single_apply, Ω]
          ring
        · simp [r, v, a, K, Matrix.mul_apply, Ω, hb]
      have hi (i : ι) : r (.inl i) = (L p * M) i j := by
        simp [r, v, a, K, Matrix.mul_apply, Ω]
      have h := hnorm r
      simp only [hr, mul_pow, ← Finset.mul_sum, hdiag] at h
      refine h.trans (le_of_eq ?_)
      change (∑ b : ι ⊕ (σ × ι), r b ^ 2) = _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [hi, he]
      congr 1
      rw [Finset.sum_comm]
      simp
    have hp (p : σ) : k ^ 2 * (∑ j, P (.inr (p,j)) (.inr (p,j))) ≤
        (∑ i, ∑ j, (L p * M) i j ^ 2) + ∑ i, ∑ j, E i j ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_comm (f := fun i j => (L p * M) i j ^ 2),
        Finset.sum_comm (f := fun i j => E i j ^ 2), ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hcol p j
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hs
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)) hs
    rw [← htr] at hdim
    unfold Ω at hdim
    rw [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul,
      Fintype.sum_sum_type, Fintype.sum_prod_type] at hdim
    unfold N d q
    simp only [Matrix.of_apply]
    unfold q at hdim
    linarith only [hdim]
  · have h (j : ι) : (∑ i, N i j ^ 2) ≤ 1 := by
      obtain ⟨z, hz', _⟩ := hvec (Pi.single j 1)
      have hle := (le_add_of_nonneg_right
        (show 0 ≤ ∑ p, ∑ i, z p i ^ 2 by positivity)).trans hz'
      simpa [Matrix.mulVec_single, Pi.single_apply, ite_pow] using hle
    rw [Finset.sum_comm]
    simpa [d] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

theorem auxB130000L3 : (
∀ (ι ρ τ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype τ] [DecidableEq τ] (M : Matrix ρ ι ℝ) (U : τ → τ → Matrix ι ρ ℝ), let k : ℝ := (Fintype.card τ : ℝ); let D : Matrix ι ρ ℝ := Matrix.of fun i ν => ∑ s : τ, U s s i ν; let F (s t : τ) (i j : ι) : ℝ := (∑ ν : ρ, U s t i ν * M ν j) - (if i = j ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s : τ, ∑ t : τ, ∑ i : ι, ∑ j : ι, (F s t i j) ^ 2; let E (i j : ι) : ℝ := (D * M) i j - (if i = j then k else 0); let L (p : τ × τ) : Matrix ι ρ ℝ := Matrix.of fun i ν => 2 * k * U p.1 p.2 i ν - 2 * (if p.1 = p.2 then D i ν else 0); 3 ≤ k → (∑ i : ι, ∑ j : ι, (E i j) ^ 2) ≤ k * e ∧ (∑ p : τ × τ, ∑ i : ι, ∑ j : ι, ((L p * M) i j) ^ 2) + k ^ 2 * (∑ i : ι, ∑ j : ι, (E i j) ^ 2) ≤ k ^ 2 * (k + 1) * e
) :=
by
  intro ι ρ τ _ _ _ _ _ M U k D F e E L hk
  have hk0 : 0 < k := by linarith only [hk]
  have hE (i j : ι) : E i j = ∑ s, F s s i j := by
    simp only [E, Matrix.mul_apply, D, Matrix.of_apply, Finset.sum_mul, F,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    by_cases h : i = j <;> simp [h, k]
  have hL (s t : τ) (i j : ι) :
      (L (s, t) * M) i j = 2 * k * F s t i j - (if s = t then 2 * E i j else 0) := by
    by_cases h : s = t
    · simp only [L, Matrix.mul_apply, Matrix.of_apply, F, E, if_pos h, h,
        and_true, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      by_cases hij : i = j <;> simp [hij] <;> ring
    · simp [L, Matrix.mul_apply, F, h, mul_assoc, Finset.mul_sum]
  have hentry (i j : ι) :
      (∑ s, ∑ t, ((L (s, t) * M) i j) ^ 2) =
        4 * k ^ 2 * (∑ s, ∑ t, F s t i j ^ 2) - 4 * k * E i j ^ 2 := by
    have hsq (s t : τ) :
        ((L (s, t) * M) i j) ^ 2 = 4 * k ^ 2 * F s t i j ^ 2 +
          (if s = t then 4 * E i j ^ 2 - 8 * k * E i j * F s s i j else 0) := by
      rw [hL]
      by_cases h : s = t
      · subst t
        rw [if_pos rfl, if_pos rfl]
        ring
      · rw [if_neg h, if_neg h]
        ring
    simp_rw [hsq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hE]
    unfold k
    ring
  have swap (f : τ → τ → ι → ι → ℝ) :
      (∑ s, ∑ t, ∑ i, ∑ j, f s t i j) = ∑ i, ∑ j, ∑ s, ∑ t, f s t i j := by
    have h : (∑ p : τ × τ, ∑ x : ι × ι, f p.1 p.2 x.1 x.2) =
        ∑ x : ι × ι, ∑ p : τ × τ, f p.1 p.2 x.1 x.2 := Finset.sum_comm
    simpa only [Fintype.sum_prod_type] using h
  let a := ∑ i, ∑ j, E i j ^ 2
  let b := ∑ p, ∑ i, ∑ j, ((L p * M) i j) ^ 2
  have hid : b = 4 * k ^ 2 * e - 4 * k * a := by
    unfold b e a
    rw [Fintype.sum_prod_type, swap (fun s t i j => ((L (s, t) * M) i j) ^ 2),
      swap (fun s t i j => F s t i j ^ 2)]
    simp only [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htrace : a ≤ k * e := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * k by positivity)
    linarith only [hid, hb]
  refine ⟨htrace, ?_⟩
  change b + k ^ 2 * a ≤ k ^ 2 * (k + 1) * e
  linarith only [hid, mul_nonneg hk0.le ha,
    mul_le_mul_of_nonneg_left htrace (mul_nonneg hk0.le (sub_nonneg.mpr hk))]

theorem auxB130000L4 : (
∀ (ι ρ τ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype τ] [DecidableEq τ] (M : Matrix ρ ι ℝ) (U : τ → τ → Matrix ι ρ ℝ), let d : ℝ := (Fintype.card ι : ℝ); let k : ℝ := (Fintype.card τ : ℝ); let D : Matrix ι ρ ℝ := Matrix.of fun i ν => ∑ s : τ, U s s i ν; let F (s t : τ) (i j : ι) : ℝ := (∑ ν : ρ, U s t i ν * M ν j) - (if i = j ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s : τ, ∑ t : τ, ∑ i : ι, ∑ j : ι, (F s t i j) ^ 2; 3 ≤ k → d ≤ (Fintype.card ρ : ℝ) → ∃ Y : ρ → ι → ℝ, 7 * d * k ≤ 8 * (∑ ν : ρ, ∑ i : ι, Y ν i * D i ν) + 14 * k ^ 2 * (k * ((Fintype.card ρ : ℝ) - d) + e) ∧ ∀ ν : ρ, ∃ z : τ × τ → ι → ℝ, (∑ i : ι, (Y ν i) ^ 2) + (∑ p : τ × τ, ∑ i : ι, (z p i) ^ 2) ≤ (∑ i : ι, (M ν i) ^ 2) ∧ ∀ s t : τ, (∑ i : ι, z (s, t) i * D i ν) = 2 * k * (∑ i : ι, Y ν i * U s t i ν) - 2 * (if s = t then (∑ i : ι, Y ν i * D i ν) else 0)
) :=
by
  intro ι ρ τ _ _ _ _ _ M U d k D F e hk hdr
  have hk0 : 0 < k := by linarith only [hk]
  let E (i j : ι) := (D * M) i j - (if i = j then k else 0)
  let L (p : τ × τ) : Matrix ι ρ ℝ := Matrix.of fun i ν =>
    2 * k * U p.1 p.2 i ν - 2 * (if p.1 = p.2 then D i ν else 0)
  obtain ⟨N, hcost, hN, hvec⟩ := auxB130000L2 ι ρ (τ × τ) M D L k
  obtain ⟨hE, hL⟩ := auxB130000L3 ι ρ τ M U hk
  have hq : (Fintype.card (τ × τ) : ℝ) = k ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  rw [hq] at hcost
  have htr : d - k ^ 2 * ((Fintype.card ρ : ℝ) - d) - (∑ i, N i i) ≤
      (k + 1) * e := by
    apply le_of_mul_le_mul_left _ (pow_pos hk0 2)
    rw [← mul_assoc (k ^ 2) (k + 1) e]
    exact hcost.trans hL
  let Y (ν : ρ) := N.mulVec (M ν)
  refine ⟨Y, ?_, ?_⟩
  · let X := ∑ i, ∑ j, N i j * E i j
    have hS : (∑ ν, ∑ i, Y ν i * D i ν) = k * (∑ i, N i i) + X := by
      unfold X
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j, N i j * (D * M) i j := by
          simp only [Y, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ν _ => by ring
        _ = _ := by
          simp [E, mul_sub, Finset.sum_sub_distrib, mul_ite]
          ring
    have hs : 0 ≤ k ^ 2 * (∑ i, ∑ j, N i j ^ 2) + 8 * k * X +
        16 * (∑ i, ∑ j, E i j ^ 2) := by
      unfold X
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      linarith only [sq_nonneg (k * N i j + 4 * E i j)]
    change (∑ i, ∑ j, E i j ^ 2) ≤ k * e at hE
    change (∑ i, ∑ j, N i j ^ 2) ≤ d at hN
    have hx : 0 ≤ k * d + 8 * X + 16 * e := by
      apply le_of_mul_le_mul_left _ hk0
      linarith only [hs, mul_le_mul_of_nonneg_left hN (sq_nonneg k), hE]
    have he : 0 ≤ e := by unfold e; positivity
    have hc : 0 ≤ 3 * k ^ 2 - 4 * k - 8 := by
      linarith only [sq_nonneg (k - 3), hk]
    rw [hS]
    linarith only [hx, mul_le_mul_of_nonneg_left htr hk0.le, mul_nonneg hc he,
      mul_nonneg (pow_pos hk0 3).le (sub_nonneg.mpr hdr)]
  · intro ν
    obtain ⟨z, hz, hid⟩ := hvec (M ν)
    refine ⟨z, hz, ?_⟩
    intro s t
    rw [hid (s, t) ν]
    by_cases h : s = t <;>
      simp [L, h, Y, mul_sub, Finset.sum_sub_distrib,
        mul_left_comm (N.mulVec (M ν) _) (2 * k),
        mul_left_comm (N.mulVec (M ν) _) (2 : ℝ), ← Finset.mul_sum]

theorem auxB130000L5 : (
∀ (m n w r : ℕ) (A : Fin r → Matrix (Fin m) (Fin n) ℝ) (B : Fin r → Matrix (Fin n) (Fin w) ℝ) (C : Fin r → Matrix (Fin m) (Fin w) ℝ) (J : Finset (Fin w)), let d : ℝ := (m : ℝ) * (n : ℝ); let k : ℝ := (J.card : ℝ); let residual (s t : Fin w) (x y : Fin m × Fin n) : ℝ := (∑ ν : Fin r, A ν y.1 y.2 * B ν x.2 t * C ν x.1 s) - (if x = y ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s ∈ J, ∑ t ∈ J, ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n, (residual s t x y) ^ 2; let g : ℝ := ∑ ν : Fin r, Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A ν i j) ^ 2) * Real.sqrt (∑ j : Fin n, ∑ s ∈ J, (B ν j s) ^ 2) * Real.sqrt (∑ i : Fin m, ∑ s ∈ J, (C ν i s) ^ 2); 3 ≤ k → m * n ≤ r → 7 * d * k * Real.sqrt k ≤ 10 * g + 14 * k ^ 2 * Real.sqrt k * (k * ((r : ℝ) - d) + e)
) :=
by
  classical
  intro m n w r A B C J d k residual e g hk hr
  let M : Matrix (Fin r) (Fin m × Fin n) ℝ := Matrix.of fun ν x => A ν x.1 x.2
  let D (ν : Fin r) : Matrix (Fin n) J ℝ := Matrix.of fun j t => B ν j t.val
  let E (ν : Fin r) : Matrix (Fin m) J ℝ := Matrix.of fun i s => C ν i s.val
  let U (s t : J) : Matrix (Fin m × Fin n) (Fin r) ℝ :=
    Matrix.of fun x ν => D ν x.2 t * E ν x.1 s
  have hsum (f : Fin w → ℝ) : (∑ s : J, f s.val) = ∑ s ∈ J, f s := by
    simpa only [Finset.attach_eq_univ] using J.sum_attach f
  have hd : (Fintype.card (Fin m × Fin n) : ℝ) = d := by
    simp [d, Fintype.card_prod]
  have hcard : (Fintype.card J : ℝ) = k := by simp [k]
  have hk' : 3 ≤ (Fintype.card J : ℝ) := hcard.symm ▸ hk
  have hk0 : 0 < (Fintype.card J : ℝ) := by linarith only [hk']
  have hr' : (Fintype.card (Fin m × Fin n) : ℝ) ≤ (Fintype.card (Fin r) : ℝ) := by
    rw [hd, Fintype.card_fin]
    unfold d
    exact_mod_cast hr
  let F (s t : J) (x y : Fin m × Fin n) :=
    (∑ ν, U s t x ν * M ν y) - (if x = y ∧ s = t then (1 : ℝ) else 0)
  have hF (s t : J) (x y : Fin m × Fin n) :
      F s t x y = residual s.val t.val x y := by
    simp only [F, residual, U, M, D, E, Matrix.of_apply, Subtype.val_inj]
    congr 1
    exact Finset.sum_congr rfl fun ν _ => by ring
  have he : (∑ s : J, ∑ t : J, ∑ x, ∑ y, F s t x y ^ 2) = e := by
    simp_rw [hF]
    unfold e
    simp_rw [← hsum]
  obtain ⟨Y, htrace, hvec⟩ :=
    auxB130000L4 (Fin m × Fin n) (Fin r) J M U hk' hr'
  let a (ν : Fin r) := ∑ x, Y ν x * (∑ s : J, U s s x ν)
  have hcost : 7 * d * k ≤ 8 * (∑ ν, a ν) + 14 * k ^ 2 * (k * ((r : ℝ) - d) + e) := by
    rw [← hd, ← hcard, ← he]
    simpa only [Fintype.card_fin, F, a, Matrix.of_apply] using htrace
  let b (ν : Fin r) := ∑ j, ∑ t : J, D ν j t ^ 2
  let c (ν : Fin r) := ∑ i, ∑ s : J, E ν i s ^ 2
  let u (ν : Fin r) := ∑ x, M ν x ^ 2
  have hg : g = ∑ ν, Real.sqrt (u ν) * Real.sqrt (b ν) * Real.sqrt (c ν) := by
    unfold g u b c
    simp only [M, D, E, Matrix.of_apply, Fintype.sum_prod_type]
    simp_rw [← hsum]
  have hterm (ν : Fin r) : 4 * Real.sqrt k * a ν ≤
      5 * (Real.sqrt (u ν) * Real.sqrt (b ν) * Real.sqrt (c ν)) := by
    obtain ⟨z, hz, hid⟩ := hvec ν
    rw [← hcard]
    exact auxB130000L1 (Fin m) (Fin n) J (D ν) (E ν) (M ν) (Y ν) z hk0 hz hid
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun ν _ => hterm ν)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← hg] at htotal
  linarith only [htotal, mul_le_mul_of_nonneg_right hcost (Real.sqrt_nonneg k)]

theorem auxB140000L1 : (
∀ (m n w r : ℕ) (A : Fin r → Matrix (Fin m) (Fin n) ℝ) (B : Fin r → Matrix (Fin n) (Fin w) ℝ) (C : Fin r → Matrix (Fin m) (Fin w) ℝ), let d : ℝ := (m : ℝ) * (n : ℝ); let frob (a b : ℕ) (M : Matrix (Fin a) (Fin b) ℝ) : ℝ := Real.sqrt (∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2); let residual (s t : Fin w) (x y : Fin m × Fin n) : ℝ := (∑ ν : Fin r, A ν y.1 y.2 * B ν x.2 t * C ν x.1 s) - (if x = y ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s : Fin w, ∑ t : Fin w, ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n, (residual s t x y) ^ 2; let g : ℝ := ∑ ν : Fin r, frob m n (A ν) * frob n w (B ν) * frob m w (C ν); 7 * d * (w : ℝ) ≤ 16 * e + 8 * g
) :=
by
  classical
  intro m n w r A B C d frob residual e g
  let f (s : Fin w) (x : Fin m × Fin n) (ν : Fin r) :=
    A ν x.1 x.2 * B ν x.2 s * C ν x.1 s
  have hpoint (s : Fin w) (x : Fin m × Fin n) :
      7 ≤ 16 * (∑ y, residual s s x y ^ 2) + 8 * (∑ ν, f s x ν) := by
    have ht := Finset.single_le_sum (f := fun y => residual s s x y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have hdiag : residual s s x x = (∑ ν, f s x ν) - 1 := by
      simp [residual, f]
    rw [hdiag] at ht
    linarith only [ht, sq_nonneg (4 * (∑ ν, f s x ν) - 3)]
  calc
    _ = ∑ _s : Fin w, ∑ _x : Fin m × Fin n, (7 : ℝ) := by
      simp [d, Fintype.card_prod]
      ring
    _ ≤ ∑ s, ∑ x, (16 * (∑ y, residual s s x y ^ 2) + 8 * (∑ ν, f s x ν)) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ => hpoint s x
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun s _ => Finset.single_le_sum
          (f := fun t => ∑ x, ∑ y, residual s t x y ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ s)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hs (s : Fin w) : (∑ x, ∑ ν, f s x ν) = ∑ ν, ∑ x, f s x ν :=
          Finset.sum_comm
        simp_rw [hs]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun ν _ => Candidate.rTerm (A ν) (B ν) (C ν)

theorem auxB140000L2 : (
∀ (m n w r k : ℕ) (A : Fin r → Matrix (Fin m) (Fin n) ℝ) (B : Fin r → Matrix (Fin n) (Fin w) ℝ) (C : Fin r → Matrix (Fin m) (Fin w) ℝ), let d : ℝ := (m : ℝ) * (n : ℝ); let frob (a b : ℕ) (M : Matrix (Fin a) (Fin b) ℝ) : ℝ := Real.sqrt (∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2); let residual (s t : Fin w) (x y : Fin m × Fin n) : ℝ := (∑ ν : Fin r, A ν y.1 y.2 * B ν x.2 t * C ν x.1 s) - (if x = y ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s : Fin w, ∑ t : Fin w, ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n, (residual s t x y) ^ 2; let g : ℝ := ∑ ν : Fin r, frob m n (A ν) * frob n w (B ν) * frob m w (C ν); 3 ≤ k → k ≤ w → m * n ≤ r → 7 * d * (w : ℝ) * Real.sqrt (k : ℝ) ≤ 10 * g + 14 * (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) * ((w : ℝ) * ((r : ℝ) - d) + e)
) :=
by
  classical
  intro m n w r k A B C d frob residual e g hk3 hkw hr
  have hw0 : 0 < w := by omega
  have : NeZero w := ⟨hw0.ne'⟩
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk : 0 < (k : ℝ) := by linarith only [hk3']
  obtain ⟨J, hc, hs⟩ := Candidate.rShift hkw
  let E (s : Fin w) := ∑ t, ∑ x, ∑ y, residual s t x y ^ 2
  let G (S : Finset (Fin w)) := ∑ ν, frob m n (A ν) *
    Real.sqrt (∑ j, ∑ s ∈ S, B ν j s ^ 2) * Real.sqrt (∑ i, ∑ s ∈ S, C ν i s ^ 2)
  have hg : (∑ i, G (J i)) ≤ (k : ℝ) * g := by
    unfold G g frob
    simp only [mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ν _
    rw [← Finset.mul_sum, mul_left_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (Candidate.rMean J hs (B ν) (C ν)) (Real.sqrt_nonneg _)
  have hp (i : Fin w) :
      7 * d * k * Real.sqrt k ≤ 10 * G (J i) + 14 * (k : ℝ) ^ 2 * Real.sqrt k *
        ((k : ℝ) * ((r : ℝ) - d) + (∑ s ∈ J i, E s)) := by
    have hsub : (∑ s ∈ J i, ∑ t ∈ J i, ∑ x, ∑ y, residual s t x y ^ 2) ≤
        ∑ s ∈ J i, E s :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hi : 3 ≤ ((J i).card : ℝ) := by rw [hc i]; exact hk3'
    have hh := auxB130000L5 m n w r A B C (J i) hi hr
    rw [hc i] at hh
    refine hh.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hsub) (by positivity))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hs E] at ht
  have he : (∑ s, E s) = e := rfl
  rw [he] at ht
  apply le_of_mul_le_mul_left _ hk
  linarith only [ht, hg]

theorem auxB140000L3 : (
∀ (d W u e : ℝ), 0 < d → 0 < W → 0 ≤ u → 0 ≤ e → let R : ℝ := W * u + e; let H : ℝ := d + u * W ^ 2 + W * e; ∃ y : ℝ, 0 < y ∧ y ≤ W ∧ y ^ 2 * H = d * W ^ 2 ∧ y ^ 2 * e ≤ d * W ∧ y ^ 2 * R ≤ d * W
) :=
by
  intro d W u e hd hW hu he R H
  have heR : e ≤ R := le_add_of_nonneg_left (mul_nonneg hW.le hu)
  have hHdef : H = d + W * R := by
    unfold H R
    ring
  have hdH : d ≤ H := by
    rw [hHdef]
    exact le_add_of_nonneg_right (mul_nonneg hW.le (he.trans heR))
  have hH : 0 < H := hd.trans_le hdH
  let y := Real.sqrt (d * W ^ 2 / H)
  have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hyH : y ^ 2 * H = d * W ^ 2 := by
    unfold y
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hH.ne']
  have hyW : y ≤ W := by
    apply le_of_sq_le_sq _ hW.le
    apply le_of_mul_le_mul_left _ hd
    rw [mul_comm d (y ^ 2), ← hyH]
    exact mul_le_mul_of_nonneg_left hdH (sq_nonneg y)
  have hyR : y ^ 2 * R ≤ d * W := by
    apply le_of_mul_le_mul_left _ hW
    rw [hHdef] at hyH
    linarith only [hyH, mul_nonneg (sq_nonneg y) hd.le]
  exact ⟨y, hy, hyW, hyH, (mul_le_mul_of_nonneg_left heR (sq_nonneg y)).trans hyR, hyR⟩

theorem auxB140000L4 : (
∀ (N e y : ℝ), 0 ≤ N → 0 ≤ e → 0 < y → 16 * e ≤ N → y ^ 2 * e ≤ N → y ≤ 15 / 2 → 12 * N * Real.sqrt y + 80 * e ≤ 35 * N
) :=
by
  intro N e y hN he hy h16 hye hymax
  rcases le_total y (25 / 4) with h | h
  · have hs : Real.sqrt y ≤ 5 / 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Real.sq_sqrt hy.le]
      linarith only [h]
    linarith only [h16, mul_le_mul_of_nonneg_left hs hN]
  · have hs : Real.sqrt y ≤ 137 / 50 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Real.sq_sqrt hy.le]
      linarith only [hymax]
    have hsq := pow_le_pow_left₀ (by norm_num) h 2
    have he' : 625 * e ≤ 16 * N := by
      linarith only [hye, mul_le_mul_of_nonneg_right hsq he]
    linarith only [hN, he', mul_le_mul_of_nonneg_left hs hN]

theorem auxB140000L5 : (
∀ t : ℝ, 0 ≤ t → 1 ≤ 4 * t ^ 2 → 5 * t ^ 2 ≤ 2 → 3 ≤ 7 * t * (1 - 2 * t ^ 4)
) :=
by
  intro t ht hmin hmax
  have hlo : 1 / 2 ≤ t := by
    apply le_of_sq_le_sq _ ht
    linarith only [hmin]
  have hhi : t ≤ 19 / 30 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hmax]
  have hs : t ^ 4 + t ^ 3 / 2 + t ^ 2 / 4 + t / 8 + 1 / 16 ≤ 17 / 32 := by
    linarith only [hhi, pow_le_pow_left₀ ht hhi 2, pow_le_pow_left₀ ht hhi 3,
      pow_le_pow_left₀ ht hhi 4]
  linarith only [hhi, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hs)]

theorem auxB140000L6 : (
∀ (w : ℕ) (N R y : ℝ), 0 ≤ N → 15 / 2 ≤ y → y ≤ (w : ℝ) → y ^ 2 * R ≤ N → ∃ k : ℕ, 3 ≤ k ∧ k ≤ w ∧ 3 * N * Real.sqrt y + 14 * (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) * R ≤ 7 * N * Real.sqrt (k : ℝ)
) :=
by
  intro w N R y hN hy hyw hR
  have hy0 : 0 < y := by linarith only [hy]
  let k := ⌊2 * y / 5⌋₊
  have hk3 : 3 ≤ k := by
    apply Nat.le_floor
    norm_num
    linarith only [hy]
  have hupper : (k : ℝ) ≤ 2 * y / 5 := Nat.floor_le (by positivity)
  have hlower : 2 * y / 5 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkw : k ≤ w := by
    have h : (k : ℝ) ≤ (w : ℝ) := by linarith only [hupper, hy0, hyw]
    exact_mod_cast h
  refine ⟨k, hk3, hkw, ?_⟩
  let t := Real.sqrt (k : ℝ) / Real.sqrt y
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t * Real.sqrt y = Real.sqrt (k : ℝ) :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hy0).ne'
  have ht2 : t ^ 2 * y = (k : ℝ) := by
    have h := congrArg (fun x : ℝ => x ^ 2) hs
    simpa only [mul_pow, Real.sq_sqrt hy0.le, Real.sq_sqrt (Nat.cast_nonneg k)] using h
  have hmin : 1 ≤ 4 * t ^ 2 := by
    have hk : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    apply le_of_mul_le_mul_right _ hy0
    linarith only [ht2, hlower, hk]
  have hmax : 5 * t ^ 2 ≤ 2 := by
    apply le_of_mul_le_mul_right _ hy0
    linarith only [ht2, hupper]
  have hmain := mul_le_mul_of_nonneg_right (auxB140000L5 t ht hmin hmax)
    (mul_nonneg hN (Real.sqrt_nonneg y))
  have hcost : (k : ℝ) ^ 2 * R ≤ t ^ 4 * N := by
    calc
      _ = (t ^ 2 * y) ^ 2 * R := by rw [ht2]
      _ = t ^ 4 * (y ^ 2 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  rw [← hs]
  linarith only [hmain, mul_le_mul_of_nonneg_right hcost (mul_nonneg ht (Real.sqrt_nonneg y))]

theorem target : target_prop := by
  classical
  intro m n w r hw hm hn hr A B C d frob residual e g he
  have hw0 : 0 < w := by omega
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw0
  have hd : 0 < d := by
    have hm0 : 0 < m := by omega
    have hn0 : 0 < n := by omega
    unfold d
    positivity
  have hu : 0 ≤ (r : ℝ) - d := sub_nonneg.mpr (by unfold d; exact_mod_cast hr)
  have he0 : 0 ≤ e := by unfold e; positivity
  let H := d + ((r : ℝ) - d) * (w : ℝ) ^ 2 + (w : ℝ) * e
  have hH : 0 < H := by unfold H; positivity
  have hN := (mul_pos hd hw').le
  obtain ⟨y, hy, hyw, hyH, hye, hyR⟩ :=
    auxB140000L3 d w ((r : ℝ) - d) e hd hw' hu he0
  change y ^ 2 * H = d * (w : ℝ) ^ 2 at hyH
  have hmain : 3 * (d * (w : ℝ)) * Real.sqrt y ≤ 10 * g := by
    rcases le_total y (15 / 2) with hs | hs
    · have hb : 7 * d * (w : ℝ) ≤ 16 * e + 8 * g :=
        auxB140000L1 m n w r A B C
      have ht := auxB140000L4 (d * w) e y hN he0 hy he hye hs
      linarith only [hb, ht]
    · obtain ⟨k, hk3, hkw, hc⟩ :=
        auxB140000L6 w (d * w) ((w : ℝ) * ((r : ℝ) - d) + e) y hN hs hyw hyR
      have ha : 7 * d * (w : ℝ) * Real.sqrt (k : ℝ) ≤
          10 * g + 14 * (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) *
            ((w : ℝ) * ((r : ℝ) - d) + e) :=
        auxB140000L2 m n w r k A B C hk3 hkw hr
      linarith only [hc, ha]
  have hf := Candidate.rFinish d w (H / 256) (5 * g / 48) y hd hw' (by positivity) hy
    (by linarith only [hyH]) (by linarith only [hmain])
  calc
    81 * d ^ 5 * (w : ℝ) ^ 6 = 81 * (d ^ 5 * (w : ℝ) ^ 6) := by ring
    _ ≤ 81 * (128 ^ 4 * (H / 256) * (5 * g / 48) ^ 4) :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    _ = 10000 * H * g ^ 4 := by ring

end R3ThreeTenths

#print axioms R3ThreeTenths.target
