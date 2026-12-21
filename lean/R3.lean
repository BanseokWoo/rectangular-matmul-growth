import Mathlib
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
      d ^ 5 * (w : ℝ) ^ 6 ≤
        (128 : ℝ) ^ 4 *
          (d + ((r : ℝ) - d) * (w : ℝ) ^ 2 + (w : ℝ) * e) *
          g ^ 4

namespace Candidate

theorem auxB121000L1 : (
∀ (ι κ : Type) [Fintype ι] [Fintype κ] (M : Matrix κ ι ℝ) (V : Submodule ℝ (ι → ℝ)) (t : ℝ), 0 < t → ∃ W : Submodule ℝ (ι → ℝ), W ≤ V ∧ t * ((Module.finrank ℝ V : ℝ) - (Module.finrank ℝ W : ℝ)) ≤ (∑ i : κ, ∑ j : ι, (M i j) ^ 2) ∧ ∀ x : ι → ℝ, x ∈ W → (∑ i : κ, (M.mulVec x i) ^ 2) ≤ t * (∑ j : ι, (x j) ^ 2)
) :=
by
  classical
  intro ι κ _ _ M V t ht
  generalize hn : Module.finrank ℝ V = n
  induction n using Nat.strong_induction_on generalizing M V with
  | h n ih =>
    by_cases good : ∀ x : ι → ℝ, x ∈ V →
        (∑ i : κ, (M.mulVec x i) ^ 2) ≤ t * (∑ j : ι, (x j) ^ 2)
    · refine ⟨V, le_rfl, ?_, good⟩
      rw [hn, sub_self, mul_zero]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    push Not at good
    obtain ⟨y, hy, hbad⟩ := good
    let s : ℝ := ∑ j : ι, (y j) ^ 2
    have hs : 0 < s := by
      have hne : y ≠ 0 := by
        intro h
        subst y
        simp at hbad
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      change y j ≠ 0 at hj
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
    let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => ∑ j : ι, y j * x j
        map_add' := by
          intro x z
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
    let U := V ⊓ LinearMap.ker f
    have hUV : U ≤ V := inf_le_left
    have hlt : U < V := by
      refine lt_of_le_not_ge hUV ?_
      intro h
      have hz : f y = 0 := LinearMap.mem_ker.mp (h hy).2
      change (∑ j : ι, y j * y j) = 0 at hz
      exact hs.ne' (by simpa only [s, pow_two] using hz)
    have hdim : Module.finrank ℝ U < n := by
      rw [← hn]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hd : n = Module.finrank ℝ U + 1 := by
      have h₁ := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker f)
      have h₂ := f.finrank_range_add_finrank_ker
      have h₃ := (LinearMap.range f).finrank_le
      rw [Module.finrank_self] at h₃
      have h₄ := (V ⊔ LinearMap.ker f).finrank_le
      unfold U at hdim ⊢
      omega
    let a : κ → ℝ := fun i => M.mulVec y i / s
    let N : Matrix κ ι ℝ := Matrix.of fun i j => M i j - a i * y j
    have hrow (i : κ) :
        (∑ j : ι, (N i j) ^ 2) + (M.mulVec y i) ^ 2 / s =
        ∑ j : ι, (M i j) ^ 2 := by
      have he (j : ι) : (N i j) ^ 2 =
          (M i j) ^ 2 - (2 * a i) * (M i j * y j) + (a i) ^ 2 * (y j) ^ 2 := by
        change (M i j - a i * y j) ^ 2 = _
        ring
      simp_rw [he]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (∑ j : ι, (M i j) ^ 2) - (2 * a i) * (M.mulVec y i) +
        (a i) ^ 2 * s + (M.mulVec y i) ^ 2 / s = _
      unfold a
      field_simp
      ring
    have hdrop : (∑ i : κ, ∑ j : ι, (N i j) ^ 2) + t ≤
        ∑ i : κ, ∑ j : ι, (M i j) ^ 2 := by
      have he := Finset.sum_congr (s₁ := (Finset.univ : Finset κ)) rfl (fun i _ => hrow i)
      rw [Finset.sum_add_distrib, ← Finset.sum_div] at he
      rw [← he]
      exact add_le_add_right ((lt_div_iff₀ hs).mpr hbad).le _
    obtain ⟨W, hWU, hcost, hW⟩ := ih _ hdim N U rfl
    refine ⟨W, hWU.trans hUV, ?_, ?_⟩
    · rw [hd, Nat.cast_add, Nat.cast_one]
      linarith only [hcost, hdrop]
    · intro x hx
      have hz : f x = 0 := LinearMap.mem_ker.mp (hWU hx).2
      change (∑ j : ι, y j * x j) = 0 at hz
      have he : N.mulVec x = M.mulVec x := by
        funext i
        change (∑ j : ι, (M i j - a i * y j) * x j) = ∑ j : ι, M i j * x j
        simp only [sub_mul, mul_assoc (a i), Finset.sum_sub_distrib, ← Finset.mul_sum, hz,
          mul_zero, sub_zero]
      rw [← he]
      exact hW x hx

theorem auxB121000L2 : (
∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : Submodule ℝ (ι → ℝ)), ∃ P : Matrix ι ι ℝ, (∀ i j : ι, P i j = P j i) ∧ (∀ x : ι → ℝ, P.mulVec x ∈ V) ∧ (∀ x : ι → ℝ, x ∈ V → P.mulVec x = x) ∧ (∀ x : ι → ℝ, (∑ i : ι, (P.mulVec x i) ^ 2) ≤ ∑ i : ι, (x i) ^ 2) ∧ (∑ i : ι, P i i) = (Module.finrank ℝ V : ℝ) ∧ (∑ i : ι, ∑ j : ι, (P i j) ^ 2) = (Module.finrank ℝ V : ℝ)
) :=
by
  classical
  intro ι _ _ V
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let W := V.map e.symm.toLinearMap
  let b := stdOrthonormalBasis ℝ W
  let u := fun k : Fin (Module.finrank ℝ W) => e (b k : EuclideanSpace ℝ ι)
  have hdim : Module.finrank ℝ W = Module.finrank ℝ V :=
    LinearEquiv.finrank_eq (V.equivMapOfInjective _ e.symm.injective) |>.symm
  have hmem (k : Fin (Module.finrank ℝ W)) : u k ∈ V := by
    obtain ⟨x, hx, he⟩ := (b k).property
    unfold u
    rw [← he]
    simpa using hx
  have hip (x y : W) : inner ℝ x y = ∑ i, e x i * e y i := by
    change inner ℝ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) = _
    simp [PiLp.inner_apply, e, mul_comm]
  have hu (k : Fin (Module.finrank ℝ W)) : ∑ i, u k i * u k i = 1 := by
    rw [← hip (b k) (b k)]
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  let P : Matrix ι ι ℝ := Matrix.of fun i j => ∑ k, u k i * u k j
  have hsym (i j : ι) : P i j = P j i := by
    simp [P, mul_comm]
  have hP (x : ι → ℝ) : P.mulVec x = ∑ k, (∑ j, u k j * x j) • u k := by
    ext i
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.sum_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hrange (x : ι → ℝ) : P.mulVec x ∈ V := by
    rw [hP]
    exact V.sum_mem fun k _ => V.smul_mem _ (hmem k)
  have hfix (x : ι → ℝ) (hx : x ∈ V) : P.mulVec x = x := by
    let y : W := ⟨e.symm x, x, hx, rfl⟩
    let f := e.toLinearMap.comp W.subtype
    have hf : f y = x := e.apply_symm_apply x
    have hy := congrArg f (b.sum_repr y)
    rw [hP, ← hf]
    simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, hip] at hy
    exact hy
  have htr : (∑ i, P i i) = (Module.finrank ℝ V : ℝ) := by
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp [hu, hdim]
  have hswap (x y : ι → ℝ) :
      (∑ i, y i * P.mulVec x i) = ∑ i, P.mulVec y i * x i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
    ring
  have hin (x : ι → ℝ) :
      (∑ i, (P.mulVec x i)^2) = ∑ i, P.mulVec x i * x i := by
    simp only [pow_two]
    rw [hswap x (P.mulVec x), hfix _ (hrange x)]
  refine ⟨P, hsym, hrange, hfix, ?_, htr, ?_⟩
  · intro x
    have h : 0 ≤ ∑ i, (x i - P.mulVec x i)^2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc (2 : ℝ), ← Finset.mul_sum] at h
    have hh := hin x
    simp_rw [mul_comm (P.mulVec x _) (x _)] at hh
    linarith
  · rw [Finset.sum_comm, ← htr]
    apply Finset.sum_congr rfl
    intro j _
    simpa [Matrix.mulVec_single, Pi.single_apply] using hin (Pi.single j 1)

theorem auxB121000L3 : (
∀ (ι ρ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] (A : Matrix ρ ι ℝ) (U : Matrix ι ρ ℝ) (k : ℝ), 0 < k → let R (i j : ι) : ℝ := (∑ ν : ρ, U i ν * A ν j) - (if i = j then k else 0); ∃ G : Submodule ℝ (ι → ℝ), ∃ L : (ρ → ℝ) →ₗ[ℝ] (ι → ℝ), k ^ 2 * ((Fintype.card ι : ℝ) - (Module.finrank ℝ G : ℝ)) ≤ 2 * (∑ i : ι, ∑ j : ι, (R i j) ^ 2) ∧ (∀ x : ι → ℝ, x ∈ G → L (A.mulVec x) = x) ∧ (∀ z : ρ → ℝ, k ^ 2 * (∑ i : ι, (L z i) ^ 2) ≤ 12 * (∑ i : ι, (U.mulVec z i) ^ 2)) ∧ Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ G ≤ Fintype.card ρ
) :=
by
  classical
  intro ι ρ _ _ _ A U k hk R
  let M : Matrix ι ι ℝ := Matrix.of R
  obtain ⟨G, _, hcost, hG⟩ := auxB121000L1 ι ι M ⊤ (k ^ 2 / 2) (by positivity)
  obtain ⟨P, _, hmem, hfix, hcontract, _, _⟩ := auxB121000L2 ι G
  have hM : M = U * A - k • (1 : Matrix ι ι ℝ) := by
    ext i j
    simp [M, R, Matrix.mul_apply, Matrix.one_apply, mul_ite]
  let F : (ρ → ℝ) →ₗ[ℝ] G :=
    (P.mulVecLin.comp U.mulVecLin).codRestrict G (fun z => hmem (U.mulVec z))
  let T : G →ₗ[ℝ] G := F.comp (A.mulVecLin.comp G.subtype)
  have hbound (x : G) :
      k ^ 2 * (∑ i, (x.val i) ^ 2) ≤ 12 * (∑ i, ((T x).val i) ^ 2) := by
    let a := (T x).val
    let b := P.mulVec (M.mulVec x.val)
    have hd : a - b = k • x.val := by
      have he : M.mulVec x.val = U.mulVec (A.mulVec x.val) - k • x.val := by
        rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec]
      change P.mulVecLin (U.mulVec (A.mulVec x.val)) -
        P.mulVecLin (M.mulVec x.val) = _
      rw [he, map_sub, sub_sub_cancel, map_smul]
      rw [show P.mulVecLin x.val = x.val from hfix _ x.property]
    have hb : (∑ i, (b i) ^ 2) ≤ k ^ 2 / 2 * (∑ i, (x.val i) ^ 2) :=
      (hcontract _).trans (hG _ x.property)
    have hs : (∑ i, 2 * (k ^ 2 * (x.val i) ^ 2)) ≤
        ∑ i, (6 * (a i) ^ 2 + 3 * (b i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : a i - b i = k * x.val i := congrFun hd i
      rw [← mul_pow, ← hi]
      linarith only [sq_nonneg (2 * a i + b i)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hs
    change _ ≤ 12 * (∑ i, (a i) ^ 2)
    linarith only [hs, hb]
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := hbound x
    rw [hx] at h
    simp at h
    by_contra hne
    have hv : x.val ≠ 0 := fun hz => hne (Subtype.ext hz)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    change x.val i ≠ 0 at hi
    have hp : 0 < ∑ j, (x.val j) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    exact (not_le_of_gt (mul_pos (pow_pos hk 2) hp)) h
  let E : G ≃ₗ[ℝ] G := LinearEquiv.ofBijective T
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let L := G.subtype.comp (E.symm.toLinearMap.comp F)
  have hLA (x : ι → ℝ) (hx : x ∈ G) : L (A.mulVec x) = x := by
    let y : G := ⟨x, hx⟩
    exact congrArg G.subtype (E.symm_apply_apply y)
  refine ⟨G, L, ?_, hLA, ?_, ?_⟩
  · rw [finrank_top, Module.finrank_pi] at hcost
    change _ ≤ 2 * (∑ i, ∑ j, (M i j) ^ 2)
    linarith only [hcost]
  · intro z
    have h := hbound (E.symm (F z))
    rw [show T (E.symm (F z)) = F z from E.apply_symm_apply (F z)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hcontract (U.mulVec z)) (by norm_num))
  · have hsub : G ≤ LinearMap.range L := by
      intro x hx
      exact ⟨A.mulVec x, hLA x hx⟩
    have hr := Submodule.finrank_mono hsub
    have he := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at he
    omega

theorem auxB121000L5 : (
∀ (ι κ τ : Type) [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ] (B : Matrix κ τ ℝ) (C : Matrix ι τ ℝ) (y : ι × κ → ℝ) (a : ℝ), let k : ℝ := (Fintype.card τ : ℝ); let q : ℝ := (∑ x : ι × κ, (y x) ^ 2) * (∑ j : κ, ∑ t : τ, (B j t) ^ 2) * (∑ i : ι, ∑ s : τ, (C i s) ^ 2); let R (s t : τ) : ℝ := (∑ x : ι × κ, y x * (B x.2 t * C x.1 s)) - (if s = t then a else 0); 0 < k → k ^ 2 * (∑ s : τ, ∑ t : τ, (R s t) ^ 2) ≤ 3 * q → k ^ 3 * a ^ 2 ≤ 64 * q
) :=
by
  classical
  intro ι κ τ _ _ _ _ B C y a k q R hk hR
  let b := ∑ j : κ, ∑ t : τ, (B j t) ^ 2
  let c := ∑ i : ι, ∑ s : τ, (C i s) ^ 2
  let u := ∑ x : ι × κ, (y x) ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg hu hb) hc
  have htop : (Module.finrank ℝ (⊤ : Submodule ℝ (τ → ℝ)) : ℝ) = k := by
    simp [k]
  have hex : ∃ V : Submodule ℝ (τ → ℝ),
      k ≤ 2 * (Module.finrank ℝ V : ℝ) ∧
      ∀ v : τ → ℝ, v ∈ V → k * (∑ j, (B.mulVec v j) ^ 2) ≤
        2 * b * (∑ t, (v t) ^ 2) := by
    rcases hb.eq_or_lt with hz | hp
    · have hB : B = 0 := by
        ext j t
        have hj := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Finset.sum_nonneg fun t _ => sq_nonneg (B j t))).mp hz.symm j
          (Finset.mem_univ j)
        have ht := (Finset.sum_eq_zero_iff_of_nonneg
          (fun t _ => sq_nonneg (B j t))).mp hj t (Finset.mem_univ t)
        exact sq_eq_zero_iff.mp ht
      refine ⟨⊤, ?_, ?_⟩
      · rw [htop]
        linarith only [hk]
      · intro v _
        simp [← hz, hB]
    · obtain ⟨V, _, hdim, hV⟩ := auxB121000L1 τ κ B ⊤ (2 * b / k) (by positivity)
      rw [htop, div_mul_eq_mul_div, div_le_iff₀ hk] at hdim
      change 2 * b * (k - (Module.finrank ℝ V : ℝ)) ≤ b * k at hdim
      refine ⟨V, ?_, ?_⟩
      · apply le_of_mul_le_mul_left _ hp
        linarith only [hdim]
      · intro v hv
        have h := hV v hv
        rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm _ k] at h
        exact h
  obtain ⟨V, hdim, hV⟩ := hex
  let l : ℝ := Module.finrank ℝ V
  have hl : l ≤ k := by
    unfold l
    rw [← htop]
    exact_mod_cast Submodule.finrank_mono (show V ≤ ⊤ from le_top)
  obtain ⟨P, _, hmem, _, hnorm, htr, hf⟩ := auxB121000L2 τ V
  let D : ι × κ → ℝ := fun x => B.mulVec (P.mulVec (C x.1)) x.2
  have hD : k * (∑ x, (D x) ^ 2) ≤ 2 * b * c := by
    unfold c
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (hV _ (hmem (C i))).trans
      (mul_le_mul_of_nonneg_left (hnorm (C i)) (by positivity))
  let X := ∑ x, y x * D x
  have hX : k * X ^ 2 ≤ 2 * q := by
    calc
      _ ≤ k * (u * ∑ x, (D x) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y D) hk.le
      _ = u * (k * ∑ x, (D x) ^ 2) := mul_left_comm _ _ _
      _ ≤ u * (2 * b * c) := mul_le_mul_of_nonneg_left hD hu
      _ = 2 * q := by change _ = 2 * (u * b * c); ring
  let Z := ∑ s, ∑ t, P t s * R s t
  have hZ : k * Z ^ 2 ≤ 3 * q := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (τ × τ))
      (fun x => P x.2 x.1) (fun x => R x.1 x.2)
    simp only [Fintype.sum_prod_type] at hs
    have hf' : (∑ s, ∑ t, P t s ^ 2) = l := by rw [Finset.sum_comm]; exact hf
    rw [hf'] at hs
    calc
      _ ≤ k * (l * ∑ s, ∑ t, R s t ^ 2) := mul_le_mul_of_nonneg_left hs hk.le
      _ ≤ k * (k * ∑ s, ∑ t, R s t ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) hk.le
      _ = k ^ 2 * (∑ s, ∑ t, R s t ^ 2) := by rw [sq, mul_assoc]
      _ ≤ 3 * q := hR
  have hmain : (∑ s, ∑ t, P t s * (∑ x : ι × κ, y x * (B x.2 t * C x.1 s))) = X := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    have hswap (t : τ) :
        (∑ s, ∑ x : ι × κ, P t s * (y x * (B x.2 t * C x.1 s))) =
        ∑ x : ι × κ, ∑ s, P t s * (y x * (B x.2 t * C x.1 s)) := Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    unfold X D
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have he : Z = X - l * a := by
    unfold Z R
    simp only [mul_sub, Finset.sum_sub_distrib, hmain]
    simp [mul_ite, ← Finset.sum_mul, htr, l]
  have hdiff : k * (l * a) ^ 2 ≤ 10 * q := by
    have he' : l * a = X - Z := by linarith only [he]
    rw [he']
    linarith only [hX, hZ, mul_nonneg hk.le (sq_nonneg (X + Z))]
  have hsq : k ^ 2 ≤ (2 * l) ^ 2 := pow_le_pow_left₀ hk.le hdim 2
  calc
    k ^ 3 * a ^ 2 = k ^ 2 * (k * a ^ 2) := by ring
    _ ≤ (2 * l) ^ 2 * (k * a ^ 2) :=
      mul_le_mul_of_nonneg_right hsq (mul_nonneg hk.le (sq_nonneg _))
    _ = 4 * (k * (l * a) ^ 2) := by ring
    _ ≤ 64 * q := by linarith only [hdiff, hq]

theorem auxB121000L4 : (
∀ (ι ρ τ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype τ] [DecidableEq τ] (A : Matrix ρ ι ℝ) (U : τ → τ → Matrix ι ρ ℝ), let d : ℝ := (Fintype.card ι : ℝ); let k : ℝ := (Fintype.card τ : ℝ); let F (s t : τ) (i j : ι) : ℝ := (∑ ν : ρ, U s t i ν * A ν j) - (if i = j ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s : τ, ∑ t : τ, ∑ i : ι, ∑ j : ι, (F s t i j) ^ 2; 0 < k → d ≤ (Fintype.card ρ : ℝ) → 4 * k ^ 2 * ((Fintype.card ρ : ℝ) - d) + 16 * k * e ≤ d → ∃ W : Submodule ℝ (ι → ℝ), ∃ v : ρ → ι → ℝ, Fintype.card ι ≤ 2 * Module.finrank ℝ W ∧ (∀ x : ι → ℝ, x ∈ W → ∀ i : ι, (∑ ν : ρ, v ν i * A.mulVec x ν) = x i) ∧ ∀ ν : ρ, ∀ y : ι → ℝ, y ∈ W → k ^ 2 * (∑ s : τ, ∑ t : τ, ((∑ i : ι, y i * U s t i ν) - (if s = t then (∑ i : ι, y i * v ν i) else 0)) ^ 2) ≤ 3 * (∑ i : ι, (∑ s : τ, U s s i ν) ^ 2) * (∑ i : ι, (y i) ^ 2)
) :=
by
  classical
  intro ι ρ τ _ _ _ _ _ _ A U d k F e hk hdr hbudget
  let B : Matrix ι ρ ℝ := Matrix.of fun i ν => ∑ s, U s s i ν
  let R (i j : ι) := (∑ ν, B i ν * A ν j) - (if i = j then k else 0)
  have hR (i j : ι) : R i j = ∑ s, F s s i j := by
    simp only [R, B, Matrix.of_apply, Finset.sum_mul, F, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    by_cases h : i = j <;> simp [h, k]
  have htrace : (∑ i, ∑ j, R i j ^ 2) ≤ k * e := by
    have hcs (i j : ι) : R i j ^ 2 ≤ k * (∑ s, F s s i j ^ 2) := by
      rw [hR]
      simpa [k] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : τ => (1 : ℝ)) (fun s => F s s i j)
    calc
      _ ≤ ∑ i, ∑ j, k * (∑ s, F s s i j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
      _ = k * (∑ s, ∑ i, ∑ j, F s s i j ^ 2) := by
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm (f := fun s i => ∑ j, F s s i j ^ 2)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ k * e := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        unfold e
        apply Finset.sum_le_sum
        intro s _
        exact Finset.single_le_sum (f := fun t => ∑ i, ∑ j, F s t i j ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            sq_nonneg _) (Finset.mem_univ s)
  obtain ⟨G, L, hcost, hLA, hL, _⟩ := auxB121000L3 ι ρ A B k hk
  have hG : k ^ 2 * (d - (Module.finrank ℝ G : ℝ)) ≤ 2 * (k * e) :=
    hcost.trans (mul_le_mul_of_nonneg_left htrace (by norm_num))
  let D := (LinearMap.id : (ρ → ℝ) →ₗ[ℝ] (ρ → ℝ)) - A.mulVecLin.comp L
  let K := LinearMap.range D
  have hK : Module.finrank ℝ K + Module.finrank ℝ G ≤ Fintype.card ρ := by
    let T := A.mulVecLin.comp G.subtype
    have hinj : Function.Injective T := by
      intro x y h
      apply Subtype.ext
      exact (hLA x.val x.property).symm.trans ((congrArg L h).trans (hLA y.val y.property))
    have hsub : LinearMap.range T ≤ LinearMap.ker D := by
      rintro _ ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      change A.mulVec x.val - A.mulVec (L (A.mulVec x.val)) = 0
      rw [hLA _ x.property, sub_self]
    have hle := Submodule.finrank_mono hsub
    rw [LinearMap.finrank_range_of_inj hinj] at hle
    have he := D.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at he
    exact (Nat.add_le_add_left hle _).trans he.le
  let b := Module.finBasis ℝ K
  let N : Matrix (τ × τ × Fin (Module.finrank ℝ K)) ι ℝ :=
    Matrix.of fun p i => (U p.1 p.2.1).mulVec (b p.2.2).val i
  let V := G ⊓ LinearMap.ker N.mulVecLin
  have hV : Module.finrank ℝ G ≤ Module.finrank ℝ V +
      Fintype.card τ ^ 2 * Module.finrank ℝ K := by
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq G (LinearMap.ker N.mulVecLin)
    have h₂ := N.mulVecLin.finrank_range_add_finrank_ker
    have h₃ := (LinearMap.range N.mulVecLin).finrank_le
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← sq] at h₃
    have h₄ := (G ⊔ LinearMap.ker N.mulVecLin).finrank_le
    unfold V
    omega
  let M : Matrix (τ × τ × ι) ι ℝ := Matrix.of fun p i => F p.1 p.2.1 i p.2.2
  have hM : (∑ p, ∑ i, M p i ^ 2) = e := by
    simp only [M, Matrix.of_apply, Fintype.sum_prod_type, e]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
  obtain ⟨W, hWV, hcut, hW⟩ := auxB121000L1 ι _ M V (1 / 4) (by norm_num)
  rw [hM] at hcut
  let v : ρ → ι → ℝ := fun ν => L (Pi.single ν 1)
  refine ⟨W, v, ?_, ?_, ?_⟩
  · have hk1 : 1 ≤ k := by
      unfold k at hk ⊢
      exact_mod_cast Nat.succ_le_of_lt (show 0 < Fintype.card τ by exact_mod_cast hk)
    have he : 0 ≤ e := by
      unfold e
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg : (Module.finrank ℝ G : ℝ) ≤ d := by
      have h := G.finrank_le
      rw [Module.finrank_pi] at h
      unfold d
      exact_mod_cast h
    have hgr : d - (Module.finrank ℝ G : ℝ) ≤ 2 * (k * e) :=
      (le_mul_of_one_le_left (sub_nonneg.mpr hg) (one_le_pow₀ hk1)).trans hG
    have hkr : (Module.finrank ℝ K : ℝ) + (Module.finrank ℝ G : ℝ) ≤
        (Fintype.card ρ : ℝ) := by exact_mod_cast hK
    have hvr : (Module.finrank ℝ G : ℝ) ≤ (Module.finrank ℝ V : ℝ) +
        k ^ 2 * (Module.finrank ℝ K : ℝ) := by
      unfold k
      exact_mod_cast hV
    have hdim : d ≤ 2 * (Module.finrank ℝ W : ℝ) := by
      linarith only [hbudget, hG, hgr, hvr, hcut, le_mul_of_one_le_left he hk1,
        mul_le_mul_of_nonneg_left hkr (sq_nonneg k),
        mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hdr)]
    unfold d at hdim
    exact_mod_cast hdim
  · intro x hx i
    have hex (z : ρ → ℝ) : (∑ ν, z ν • (Pi.single ν (1 : ℝ) : ρ → ℝ)) = z := by
      funext ν
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have h := congrArg L (hex (A.mulVec x))
    rw [map_sum, hLA x (hWV hx).1] at h
    simpa only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
      mul_comm] using congrFun h i
  · intro ν y hy
    have hz (s t : τ) (z : K) : (∑ i, (U s t).mulVec z.val i * y i) = 0 := by
      let f : K →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ i, (U s t).mulVecLin x.val i * y i
          map_add' := by
            intro x w
            simp only [Submodule.coe_add, map_add, Pi.add_apply, add_mul,
              Finset.sum_add_distrib]
          map_smul' := by
            intro c x
            simp only [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply,
              RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
      have hzero (j : Fin (Module.finrank ℝ K)) : f (b j) = 0 := by
        have h : N.mulVecLin y = 0 := LinearMap.mem_ker.mp (hWV hy).2
        exact congrFun h (s, t, j)
      change f z = 0
      rw [← b.sum_repr z]
      simp only [map_sum, map_smul, hzero, smul_zero, Finset.sum_const_zero]
    have ha (s t : τ) :
        (∑ i, y i * U s t i ν) = ∑ i, y i * (U s t).mulVec (A.mulVec (v ν)) i := by
      have h := hz s t ⟨D (Pi.single ν 1), Pi.single ν 1, rfl⟩
      change (∑ i, (U s t).mulVec (Pi.single ν 1 - A.mulVec (v ν)) i * y i) = 0 at h
      rw [Matrix.mulVec_sub, Matrix.mulVec_single] at h
      simp only [Pi.sub_apply, MulOpposite.op_one, one_smul, Matrix.col_apply, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero] at h
      simpa only [mul_comm] using h
    let X (s t : τ) (j : ι) := M.mulVec y (s, t, j)
    have hid (s t : τ) :
        (∑ i, y i * U s t i ν) - (if s = t then ∑ i, y i * v ν i else 0) =
          ∑ j, X s t j * v ν j := by
      rw [ha, Matrix.mulVec_mulVec]
      change (∑ i, y i * ∑ j, ((U s t) * A) i j * v ν j) - _ =
        ∑ j, (∑ i, F s t i j * y i) * v ν j
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j i => F s t i j * y i * v ν j)]
      have hh (i j : ι) : F s t i j * y i * v ν j =
          y i * (((U s t) * A) i j * v ν j) -
            (if i = j ∧ s = t then y i * v ν j else 0) := by
        simp only [F, Matrix.mul_apply]
        split <;> ring
      simp only [hh, Finset.sum_sub_distrib, Finset.mul_sum]
      by_cases h : s = t <;> simp [h]
    have hX : (∑ s, ∑ t, ∑ j, X s t j ^ 2) ≤ 1 / 4 * (∑ i, y i ^ 2) := by
      simpa only [Fintype.sum_prod_type, X] using hW y hy
    have hv : k ^ 2 * (∑ j, v ν j ^ 2) ≤ 12 * (∑ i, (∑ s, U s s i ν) ^ 2) := by
      simpa [v, Matrix.mulVec_single, B] using hL (Pi.single ν 1)
    simp_rw [hid]
    have hcs : (∑ s, ∑ t, (∑ j, X s t j * v ν j) ^ 2) ≤
        (∑ s, ∑ t, ∑ j, X s t j ^ 2) * (∑ j, v ν j ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro s _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X s t) (v ν)
    calc
      _ ≤ k ^ 2 * ((1 / 4 * (∑ i, y i ^ 2)) * (∑ j, v ν j ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hX
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg k)
      _ = (k ^ 2 * (∑ j, v ν j ^ 2)) * (1 / 4 * (∑ i, y i ^ 2)) := by ring
      _ ≤ (12 * (∑ i, (∑ s, U s s i ν) ^ 2)) * (1 / 4 * (∑ i, y i ^ 2)) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by ring

theorem auxB121000L6 : (
∀ (m n w r : ℕ) (A : Fin r → Matrix (Fin m) (Fin n) ℝ) (B : Fin r → Matrix (Fin n) (Fin w) ℝ) (C : Fin r → Matrix (Fin m) (Fin w) ℝ) (J : Finset (Fin w)), let d : ℝ := (m : ℝ) * (n : ℝ); let k : ℝ := (J.card : ℝ); let residual (s t : Fin w) (x y : Fin m × Fin n) : ℝ := (∑ ν : Fin r, A ν y.1 y.2 * B ν x.2 t * C ν x.1 s) - (if x = y ∧ s = t then (1 : ℝ) else 0); let e : ℝ := ∑ s ∈ J, ∑ t ∈ J, ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n, (residual s t x y) ^ 2; let g : ℝ := ∑ ν : Fin r, Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A ν i j) ^ 2) * Real.sqrt (∑ j : Fin n, ∑ s ∈ J, (B ν j s) ^ 2) * Real.sqrt (∑ i : Fin m, ∑ s ∈ J, (C ν i s) ^ 2); 0 < k → m * n ≤ r → 4 * k ^ 2 * ((r : ℝ) - d) + 16 * k * e ≤ d → d * k * Real.sqrt k ≤ 16 * g
) :=
by
  classical
  intro m n w r A B C J d k residual e g hk hr hbudget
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
  have hk' : 0 < (Fintype.card J : ℝ) := hcard.symm ▸ hk
  have hr' : (Fintype.card (Fin m × Fin n) : ℝ) ≤ (Fintype.card (Fin r) : ℝ) := by
    rw [hd, Fintype.card_fin]
    unfold d
    exact_mod_cast hr
  let F (s t : J) (x z : Fin m × Fin n) :=
    (∑ ν, U s t x ν * M ν z) - (if x = z ∧ s = t then (1 : ℝ) else 0)
  have hF (s t : J) (x z : Fin m × Fin n) :
      F s t x z = residual s.val t.val x z := by
    simp only [F, residual, U, M, D, E, Matrix.of_apply, Subtype.val_inj]
    congr 1
    apply Finset.sum_congr rfl
    intro ν _
    ring
  have he : (∑ s : J, ∑ t : J, ∑ x, ∑ z, F s t x z ^ 2) = e := by
    simp_rw [hF]
    unfold e
    simp_rw [← hsum]
  have hcost : 4 * (Fintype.card J : ℝ) ^ 2 *
      ((Fintype.card (Fin r) : ℝ) - (Fintype.card (Fin m × Fin n) : ℝ)) +
      16 * (Fintype.card J : ℝ) * (∑ s : J, ∑ t : J, ∑ x, ∑ z, F s t x z ^ 2) ≤
      (Fintype.card (Fin m × Fin n) : ℝ) := by
    rw [he, hd, hcard, Fintype.card_fin]
    exact hbudget
  obtain ⟨W, v, hdim, hid, herr⟩ :=
    auxB121000L4 (Fin m × Fin n) (Fin r) J M U hk' hr' hcost
  obtain ⟨P, hsym, hmem, _, hnorm, htr, _⟩ := auxB121000L2 _ W
  let y (ν : Fin r) := P.mulVec (M ν)
  let a (ν : Fin r) := ∑ x, y ν x * v ν x
  have htrace : (∑ ν, a ν) = (Module.finrank ℝ W : ℝ) := by
    unfold a
    rw [Finset.sum_comm, ← htr]
    apply Finset.sum_congr rfl
    intro x _
    have hx : P x ∈ W := by
      have hcol : P.mulVec (Pi.single x 1) = P x := by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
        funext z
        exact hsym z x
      rw [← hcol]
      exact hmem _
    have hy (ν : Fin r) : y ν x = M.mulVec (P x) ν := by
      change (∑ z, P x z * M ν z) = ∑ z, M ν z * P x z
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    simp_rw [hy, mul_comm (M.mulVec (P x) _) (v _ x)]
    exact hid _ hx x
  let b (ν : Fin r) := ∑ j, ∑ t : J, D ν j t ^ 2
  let c (ν : Fin r) := ∑ i, ∑ s : J, E ν i s ^ 2
  let u (ν : Fin r) := ∑ x, M ν x ^ 2
  have hg : g = ∑ ν, Real.sqrt (u ν) * Real.sqrt (b ν) * Real.sqrt (c ν) := by
    unfold g u b c
    simp only [M, D, E, Matrix.of_apply, Fintype.sum_prod_type]
    simp_rw [← hsum]
  have hterm (ν : Fin r) : k * Real.sqrt k * a ν ≤
      8 * (Real.sqrt (u ν) * Real.sqrt (b ν) * Real.sqrt (c ν)) := by
    have hbc : (∑ x, (∑ s : J, U s s x ν) ^ 2) ≤ b ν * c ν := by
      unfold b c
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D ν j) (E ν i)
    let z := ∑ x, y ν x ^ 2
    have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu : 0 ≤ u ν := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb : 0 ≤ b ν := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : 0 ≤ c ν := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ha : (Fintype.card J : ℝ) ^ 3 * a ν ^ 2 ≤ 64 * (z * b ν * c ν) := by
      apply auxB121000L5 (Fin m) (Fin n) J (D ν) (E ν) (y ν) (a ν) hk'
      refine (herr ν (y ν) (hmem _)).trans ?_
      calc
        _ ≤ 3 * (b ν * c ν) * z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc (by norm_num)) hz
        _ = 3 * (z * b ν * c ν) := by ring
    rw [hcard] at ha
    have hzu : z ≤ u ν := hnorm (M ν)
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = k ^ 3 * a ν ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hk.le]
        ring
      _ ≤ 64 * (z * b ν * c ν) := ha
      _ ≤ 64 * (u ν * b ν * c ν) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hzu hb) hc) (by norm_num)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hb, Real.sq_sqrt hc]
        ring
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun ν _ => hterm ν)
  rw [← Finset.mul_sum, ← Finset.mul_sum, htrace, ← hg] at htotal
  have hdim' : d ≤ 2 * (Module.finrank ℝ W : ℝ) := by
    rw [← hd]
    exact_mod_cast hdim
  linarith only [htotal, mul_le_mul_of_nonneg_right hdim' (mul_nonneg hk.le (Real.sqrt_nonneg k))]

theorem rTerm {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) (C : Matrix ι τ ℝ) :
    (∑ s, ∑ x : ι × κ, A x.1 x.2 * B x.2 s * C x.1 s) ≤
      Real.sqrt (∑ i, ∑ j, A i j ^ 2) * Real.sqrt (∑ j, ∑ s, B j s ^ 2) *
      Real.sqrt (∑ i, ∑ s, C i s ^ 2) := by
  let u (x : ι × κ) := ∑ s, B x.2 s * C x.1 s
  let a (x : ι × κ) := A x.1 x.2
  have hu : (∑ x, u x ^ 2) ≤ (∑ j, ∑ s, B j s ^ 2) * (∑ i, ∑ s, C i s ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B j) (C i)
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  change (∑ x, a x * u x) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ ∑ i, ∑ j, A i j ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ ∑ j, ∑ s, B j s ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ ∑ i, ∑ s, C i s ^ 2 by positivity)]
  have ha : (∑ x, a x ^ 2) = ∑ i, ∑ j, A i j ^ 2 := by simp [a, Fintype.sum_prod_type]
  rw [← ha]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a u).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

theorem rBasic {m n w r : ℕ} (A : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (B : Fin r → Matrix (Fin n) (Fin w) ℝ) (C : Fin r → Matrix (Fin m) (Fin w) ℝ)
    (F : Fin w → Fin w → Fin m × Fin n → Fin m × Fin n → ℝ)
    (hf : ∀ s x, F s s x x =
      (∑ ν, A ν x.1 x.2 * B ν x.2 s * C ν x.1 s) - 1) :
    (m : ℝ) * n * w ≤ (∑ s, ∑ t, ∑ x, ∑ y, F s t x y ^ 2) +
      2 * (∑ ν, Real.sqrt (∑ i, ∑ j, A ν i j ^ 2) *
        Real.sqrt (∑ j, ∑ s, B ν j s ^ 2) * Real.sqrt (∑ i, ∑ s, C ν i s ^ 2)) := by
  let f (s : Fin w) (x : Fin m × Fin n) (ν : Fin r) := A ν x.1 x.2 * B ν x.2 s * C ν x.1 s
  have h (s : Fin w) (x : Fin m × Fin n) :
      1 ≤ (∑ y, F s s x y ^ 2) + 2 * (∑ ν, f s x ν) := by
    have ht := Finset.single_le_sum (f := fun y => F s s x y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    rw [hf] at ht
    unfold f
    linarith only [ht, sq_nonneg (∑ ν, A ν x.1 x.2 * B ν x.2 s * C ν x.1 s)]
  calc
    _ = ∑ _s : Fin w, ∑ _x : Fin m × Fin n, (1 : ℝ) := by
      simp [Fintype.card_prod]
      ring
    _ ≤ ∑ s, ∑ x, ((∑ y, F s s x y ^ 2) + 2 * (∑ ν, f s x ν)) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ => h s x
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add
      · exact Finset.sum_le_sum fun s _ => Finset.single_le_sum
          (f := fun t => ∑ x, ∑ y, F s t x y ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ s)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hs (s : Fin w) : (∑ x, ∑ ν, f s x ν) = ∑ ν, ∑ x, f s x ν := Finset.sum_comm
        simp_rw [hs]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun ν _ => rTerm (A ν) (B ν) (C ν)

theorem rShift {w k : ℕ} [NeZero w] (hk : k ≤ w) :
    ∃ J : Fin w → Finset (Fin w), (∀ i, (J i).card = k) ∧
      ∀ f : Fin w → ℝ, (∑ i, ∑ s ∈ J i, f s) = (k : ℝ) * ∑ s, f s := by
  let S := Finset.univ.map (Fin.castLEEmb hk)
  have hc : S.card = k := by simp [S]
  refine ⟨fun i => S.map (Equiv.addRight i).toEmbedding, fun i => by simp [hc], ?_⟩
  intro f
  simp only [Finset.sum_map, Equiv.toEmbedding_apply]
  change (∑ i, ∑ s ∈ S, f (s + i)) = _
  rw [Finset.sum_comm]
  have hs (s : Fin w) : (∑ i, f (s + i)) = ∑ i, f i := Equiv.sum_comp (Equiv.addLeft s) f
  simp [hs, hc]

theorem rMean {w k : ℕ} (J : Fin w → Finset (Fin w))
    (hs : ∀ f : Fin w → ℝ, (∑ i, ∑ s ∈ J i, f s) = (k : ℝ) * ∑ s, f s)
    {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix κ (Fin w) ℝ)
    (C : Matrix ι (Fin w) ℝ) :
    (∑ i, Real.sqrt (∑ j, ∑ s ∈ J i, B j s ^ 2) *
      Real.sqrt (∑ j, ∑ s ∈ J i, C j s ^ 2)) ≤
      (k : ℝ) * (Real.sqrt (∑ j, ∑ s, B j s ^ 2) *
        Real.sqrt (∑ j, ∑ s, C j s ^ 2)) := by
  have h {α : Type} [Fintype α] (M : Matrix α (Fin w) ℝ) :
      (∑ i, Real.sqrt (∑ j, ∑ s ∈ J i, M j s ^ 2) ^ 2) =
        (k : ℝ) * (∑ j, ∑ s, M j s ^ 2) := by
    have hsq (i : Fin w) := Real.sq_sqrt (show 0 ≤ ∑ j, ∑ s ∈ J i, M j s ^ 2 by positivity)
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hs (fun s => M j s ^ 2)
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (∑ j, ∑ s ∈ J i, B j s ^ 2))
    (fun i => Real.sqrt (∑ j, ∑ s ∈ J i, C j s ^ 2))).trans ?_
  rw [h B, h C, mul_pow, mul_pow,
    Real.sq_sqrt (show 0 ≤ ∑ j, ∑ s, B j s ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ ∑ j, ∑ s, C j s ^ 2 by positivity)]
  exact le_of_eq (by ring)

theorem rLift {m n w r k : ℕ} [NeZero w] (A : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (B : Fin r → Matrix (Fin n) (Fin w) ℝ) (C : Fin r → Matrix (Fin m) (Fin w) ℝ)
    (F : Fin w → Fin w → Fin m × Fin n → Fin m × Fin n → ℝ)
    (d : ℝ) (hk : 0 < (k : ℝ)) (hkw : k ≤ w)
    (he : 64 * (k : ℝ) ^ 2 * (∑ s, ∑ t, ∑ x, ∑ y, F s t x y ^ 2) ≤ d * w)
    (hl : ∀ S : Finset (Fin w), S.card = k →
      32 * (k : ℝ) * (∑ s ∈ S, ∑ t ∈ S, ∑ x, ∑ y, F s t x y ^ 2) ≤ d →
      d * k * Real.sqrt k ≤ 16 * (∑ ν, Real.sqrt (∑ i, ∑ j, A ν i j ^ 2) *
        Real.sqrt (∑ j, ∑ s ∈ S, B ν j s ^ 2) * Real.sqrt (∑ i, ∑ s ∈ S, C ν i s ^ 2))) :
    d * w * Real.sqrt k ≤ 32 * (∑ ν, Real.sqrt (∑ i, ∑ j, A ν i j ^ 2) *
      Real.sqrt (∑ j, ∑ s, B ν j s ^ 2) * Real.sqrt (∑ i, ∑ s, C ν i s ^ 2)) := by
  obtain ⟨J, hc, hs⟩ := rShift hkw
  let E (s : Fin w) := ∑ t, ∑ x, ∑ y, F s t x y ^ 2
  let a (ν : Fin r) := Real.sqrt (∑ i, ∑ j, A ν i j ^ 2)
  let b (ν : Fin r) (S : Finset (Fin w)) :=
    Real.sqrt (∑ j, ∑ s ∈ S, B ν j s ^ 2) * Real.sqrt (∑ i, ∑ s ∈ S, C ν i s ^ 2)
  let G (S : Finset (Fin w)) := ∑ ν, a ν * b ν S
  have hg : (∑ i, G (J i)) ≤ (k : ℝ) * G Finset.univ := by
    unfold G
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ν _
    rw [← Finset.mul_sum, mul_left_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (rMean J hs (B ν) (C ν)) (Real.sqrt_nonneg _)
  have hp (i : Fin w) :
      d * k * Real.sqrt k ≤ 16 * G (J i) +
        32 * (k : ℝ) ^ 2 * Real.sqrt k * (∑ s ∈ J i, E s) := by
    by_cases h : 32 * (k : ℝ) * (∑ s ∈ J i, E s) ≤ d
    · apply le_add_of_le_of_nonneg
      · have hsub : (∑ s ∈ J i, ∑ t ∈ J i, ∑ x, ∑ y, F s t x y ^ 2) ≤
            ∑ s ∈ J i, E s :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => by positivity)
        have hh := hl (J i) (hc i) ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans h)
        simpa only [G, a, b, mul_assoc] using hh
      · unfold E
        positivity
    · have hn : 0 ≤ G (J i) := by unfold G a b; positivity
      linarith only [hn, mul_le_mul_of_nonneg_right (le_of_not_ge h)
        (mul_nonneg hk.le (Real.sqrt_nonneg (k : ℝ)))]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs E] at ht
  change 64 * (k : ℝ) ^ 2 * (∑ s, E s) ≤ d * w at he
  have hres : d * w * Real.sqrt k ≤ 32 * G Finset.univ := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [ht, hg, mul_le_mul_of_nonneg_right he
      (mul_nonneg hk.le (Real.sqrt_nonneg (k : ℝ)))]
  simpa only [G, a, b, mul_assoc] using hres

theorem rWidth (d w u e : ℝ) (hd : 0 < d) (hw : 0 < w) (hu : 0 ≤ u) (he : 0 ≤ e)
    (ha : 64 * (d + u * w ^ 2 + w * e) ≤ d * w ^ 2) :
    ∃ k : ℕ, 0 < (k : ℝ) ∧ (k : ℝ) ≤ w ∧ 64 * (k : ℝ) ^ 2 * u ≤ d ∧
      64 * (k : ℝ) ^ 2 * e ≤ d * w ∧
      d * w ^ 2 ≤ 256 * (k : ℝ) ^ 2 * (d + u * w ^ 2 + w * e) := by
  let H := d + u * w ^ 2 + w * e
  have hH : 0 < H := by unfold H; positivity
  have hp : 0 < 64 * H := by positivity
  let x := Real.sqrt (d * w ^ 2 / (64 * H))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 * (64 * H) = d * w ^ 2 := by
    unfold x
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  have hx1 : 1 ≤ x := by
    apply le_of_sq_le_sq _ hx
    apply le_of_mul_le_mul_right _ hp
    rw [hx2, one_pow, one_mul]
    exact ha
  let k := ⌊x⌋₊
  have hl : (k : ℝ) ≤ x := Nat.floor_le hx
  have hh : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk : 0 < (k : ℝ) := by linarith only [hh, hx1]
  have hk1 : (1 : ℝ) ≤ k := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < k by exact_mod_cast hk)
  have htop : 64 * (k : ℝ) ^ 2 * H ≤ d * w ^ 2 := by
    linarith only [hx2, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hl 2) hp.le]
  have hu' := mul_nonneg hu (sq_nonneg w)
  have he' := mul_nonneg hw.le he
  refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ hw.le
    apply le_of_mul_le_mul_left _ hd
    have h : d ≤ 64 * H := by unfold H; linarith only [hd, hu', he']
    linarith only [htop, mul_le_mul_of_nonneg_right h (sq_nonneg (k : ℝ))]
  · apply le_of_mul_le_mul_right _ (pow_pos hw 2)
    have h : u * w ^ 2 ≤ H := by unfold H; linarith only [hd, he']
    linarith only [htop, mul_le_mul_of_nonneg_left h (show 0 ≤ 64 * (k : ℝ) ^ 2 by positivity)]
  · apply le_of_mul_le_mul_right _ hw
    have h : w * e ≤ H := by unfold H; linarith only [hd, hu']
    linarith only [htop, mul_le_mul_of_nonneg_left h (show 0 ≤ 64 * (k : ℝ) ^ 2 by positivity)]
  · change d * w ^ 2 ≤ 256 * (k : ℝ) ^ 2 * H
    have h : x ≤ 2 * (k : ℝ) := by linarith only [hh, hk1]
    linarith only [hx2, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) hp.le]

theorem rFinish (d w H g k : ℝ) (hd : 0 < d) (hw : 0 < w) (hH : 0 < H) (hk : 0 < k)
    (ht : d * w ^ 2 ≤ 256 * k ^ 2 * H) (hg : d * w * Real.sqrt k ≤ 32 * g) :
    d ^ 5 * w ^ 6 ≤ 128 ^ 4 * H * g ^ 4 := by
  have h := pow_le_pow_left₀ (by positivity) hg 4
  have hs : Real.sqrt k ^ 4 = k ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hk.le]
  rw [mul_pow, hs] at h
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (d * w) ^ 4 by positivity),
    mul_le_mul_of_nonneg_left h hH.le]

theorem target : target_prop := by
  classical
  intro m n w r hw hm hn hr A B C d frob residual e g he
  have hw0 : 0 < w := by omega
  have : NeZero w := ⟨hw0.ne'⟩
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
  by_cases ha : 64 * H ≤ d * (w : ℝ) ^ 2
  · obtain ⟨k, hk, hkw, hu', he', ht⟩ :=
      rWidth d w (r - d) e hd hw' hu he0 ha
    apply rFinish d w H g k hd hw' hH hk ht
    apply rLift A B C residual d hk (by exact_mod_cast hkw) he'
    intro S hc hs
    have hpos : 0 < (S.card : ℝ) := by rw [hc]; exact hk
    have hh := auxB121000L6 m n w r A B C S hpos hr
    rw [hc] at hh
    apply hh
    linarith only [hu', hs, hd]
  · have hb : d * w ≤ e + 2 * g := rBasic A B C residual (by
      intro s x
      simp [residual])
    apply rFinish d w H g 1 hd hw' hH (by norm_num)
    · linarith only [ha, hH]
    · rw [Real.sqrt_one, mul_one]
      linarith only [hb, he, mul_pos hd hw']

end Candidate

#print axioms Candidate.target
