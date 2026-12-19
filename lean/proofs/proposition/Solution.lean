import Target

lemma bdb1_K_cast {α β γ : Type*} {f : α → β → ℕ}
    (g : (u : α) → (v : β) → Fin (f u v) → γ)
    {u u' : α} {v v' : β} (hu : u = u') (hv : v = v') (t : Fin (f u' v')) :
    g u v (cast (by rw [hu, hv]) t) = g u' v' t := by
  subst hu; subst hv; rfl

lemma bdb1_exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hc
  exact not_le_of_gt h (Finset.sum_nonpos fun i hi => not_lt.mp fun hpos => hc ⟨i, hi, hpos⟩)

lemma bdb1_exists_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A) :
    ∃ C : Matrix ι ι ℂ, A = C.conjTranspose * C := by
  let : PartialOrder ℂ := Complex.partialOrder
  let U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
  refine ⟨D * U.conjTranspose, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc D.conjTranspose D, Matrix.diagonal_conjTranspose]
  have hD : Matrix.diagonal (star (fun i : ι => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))) * D =
      Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rw [hD]
  rw [← Matrix.mul_assoc]
  have hspec := hA.1.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hspec

lemma bdb1_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A)
    (hB : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ B) :
    0 ≤ (Matrix.trace (A * B)).re := by
  rcases bdb1_exists_conjTranspose_mul_self hA with ⟨C, rfl⟩
  rcases bdb1_exists_conjTranspose_mul_self hB with ⟨D, rfl⟩
  let M := D * C.conjTranspose
  have htr : Matrix.trace (C.conjTranspose * C * (D.conjTranspose * D)) =
      Matrix.trace (M.conjTranspose * M) := by
    calc Matrix.trace (C.conjTranspose * C * (D.conjTranspose * D))
        = Matrix.trace (D * (C.conjTranspose * C * D.conjTranspose)) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace ((D * C.conjTranspose) * (D * C.conjTranspose).conjTranspose) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M.conjTranspose * M) := Matrix.trace_mul_comm _ _
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h : (star (M j i) * M j i).re = Complex.normSq (M j i) := by
    simp [Complex.mul_re, Complex.normSq_apply]
  rw [h]
  exact Complex.normSq_nonneg _

lemma bdb1_trace_mul_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A)
    (hAtr : Matrix.trace A = 1)
    (hB : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ B) :
    (Matrix.trace (A * B)).re ≤ (Matrix.trace B).re := by
  rcases bdb1_exists_conjTranspose_mul_self hA with ⟨C, rfl⟩
  rcases bdb1_exists_conjTranspose_mul_self hB with ⟨D, rfl⟩
  have hC : (∑ i : ι, ∑ k : ι, ‖C i k‖ ^ 2) = 1 := by
    have h1 : (Matrix.trace (C.conjTranspose * C)).re = 1 := by rw [hAtr]; simp
    rw [Matrix.trace] at h1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at h1
    rw [Finset.sum_comm]
    convert h1 using 2 with k
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  have hD : (∑ i : ι, ∑ k : ι, ‖D i k‖ ^ 2) = (Matrix.trace (D.conjTranspose * D)).re := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  have htr : (Matrix.trace (C.conjTranspose * C * (D.conjTranspose * D))).re =
      ∑ i : ι, ∑ j : ι, ‖(D * C.conjTranspose) i j‖ ^ 2 := by
    let M := D * C.conjTranspose
    have h1 : Matrix.trace (C.conjTranspose * C * (D.conjTranspose * D)) =
        Matrix.trace (M * M.conjTranspose) := by
      calc Matrix.trace (C.conjTranspose * C * (D.conjTranspose * D))
          = Matrix.trace (D * (C.conjTranspose * C * D.conjTranspose)) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (M * M.conjTranspose) := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
    change (Matrix.trace (C.conjTranspose * C * (D.conjTranspose * D))).re =
        ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2
    rw [h1, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [htr, ← hD]
  have hcs : ∀ i j : ι, ‖(D * C.conjTranspose) i j‖ ^ 2 ≤
      (∑ k : ι, ‖D i k‖ ^ 2) * (∑ k : ι, ‖C j k‖ ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    calc ‖∑ k : ι, D i k * C.conjTranspose k j‖ ^ 2
        ≤ (∑ k : ι, ‖D i k * C.conjTranspose k j‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ = (∑ k : ι, ‖D i k‖ * ‖C j k‖) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj]
      _ ≤ (∑ k : ι, ‖D i k‖ ^ 2) * (∑ k : ι, ‖C j k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖D i k‖) (fun k => ‖C j k‖)
  calc ∑ i : ι, ∑ j : ι, ‖(D * C.conjTranspose) i j‖ ^ 2
      ≤ ∑ i : ι, ∑ j : ι, (∑ k : ι, ‖D i k‖ ^ 2) * (∑ k : ι, ‖C j k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
    _ = (∑ i : ι, ∑ k : ι, ‖D i k‖ ^ 2) * (∑ j : ι, ∑ k : ι, ‖C j k‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ i : ι, ∑ k : ι, ‖D i k‖ ^ 2) * 1 := by rw [hC]
    _ = ∑ i : ι, ∑ k : ι, ‖D i k‖ ^ 2 := mul_one _

lemma bdb1_mulVec_eq_zero_of_quad_re_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ M) {w : ι → ℂ}
    (h0 : (dotProduct (star w) (Matrix.mulVec M w)).re = 0) :
    Matrix.mulVec M w = 0 := by
  rcases bdb1_exists_conjTranspose_mul_self hM with ⟨D, rfl⟩
  have h1 : ∑ i : ι, Complex.normSq ((Matrix.mulVec D w) i) = 0 := by
    have h2 : dotProduct (star w) (Matrix.mulVec (D.conjTranspose * D) w) =
        dotProduct (star (Matrix.mulVec D w)) (Matrix.mulVec D w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [h2] at h0
    simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.normSq_apply]
  have hDw : Matrix.mulVec D w = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Complex.normSq_nonneg ((Matrix.mulVec D w) j))).mp h1 i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  rw [← Matrix.mulVec_mulVec, hDw, Matrix.mulVec_zero]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  classical
  let : PartialOrder ℂ := Complex.partialOrder
  let : AddLeftMono ℂ := ⟨fun a b c h => by simp only [Complex.le_def] at h ⊢; exact ⟨by simp [h.1], by simp [h.2]⟩⟩
  intro n d hn hd
  dsimp only
  intro a q ha hq ρ M krausCount K hρ hρtr hM hMsum hK hscore
  letI : NeZero d := NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hd)
  let first : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hn⟩
  let InputBasis := (k : Fin n) → Fin (a k)
  let OutputBasis := (k : Fin n) → Fin (q k)
  let Label := Fin n → ZMod d
  let winningOutcome : Label → Label → Label := fun x y k =>
    if k = first then ∑ i, x i else y k - y first
  let jointK : (x y : Label) → ((k : Fin n) → Fin (krausCount k (x k) (y k))) →
      Matrix OutputBasis InputBasis ℂ := fun x y t i j =>
    ∏ k, K k (x k) (y k) (t k) (i k) (j k)
  let encodedState : Label → Label → Matrix OutputBasis OutputBasis ℂ := fun x y =>
    ∑ t : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
      jointK x y t * ρ * (jointK x y t).conjTranspose
  have hjoint_sum : ∀ x y : Label,
      (∑ t : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
        (jointK x y t).conjTranspose * jointK x y t) = 1 := by
    intro x y
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, jointK,
      Matrix.one_apply]
    trans (∑ t : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
      ∑ o : OutputBasis,
        ∏ k : Fin n, (star (K k (x k) (y k) (t k) (o k) (i k)) *
          K k (x k) (y k) (t k) (o k) (j k)))
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun o _ => ?_
      change star (∏ k : Fin n, K k (x k) (y k) (t k) (o k) (i k)) * (∏ k : Fin n, K k (x k) (y k) (t k) (o k) (j k)) = _
      rw [star_prod, ← Finset.prod_mul_distrib]
    have hswap :
        (∑ t : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
          ∑ o : OutputBasis,
            ∏ k : Fin n, (star (K k (x k) (y k) (t k) (o k) (i k)) *
              K k (x k) (y k) (t k) (o k) (j k))) =
        ∏ k : Fin n, (∑ tk : Fin (krausCount k (x k) (y k)),
          ∑ ok : Fin (q k), star (K k (x k) (y k) tk ok (i k)) *
            K k (x k) (y k) tk ok (j k)) := by
      trans (∑ t : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
        ∏ k : Fin n, ∑ ok : Fin (q k),
          star (K k (x k) (y k) (t k) ok (i k)) * K k (x k) (y k) (t k) ok (j k))
      · refine Finset.sum_congr rfl fun t _ => ?_
        exact (Fintype.prod_sum (fun k ok =>
          star (K k (x k) (y k) (t k) ok (i k)) * K k (x k) (y k) (t k) ok (j k))).symm
      · exact (Fintype.prod_sum (fun k tk =>
          ∑ ok : Fin (q k),
            star (K k (x k) (y k) tk ok (i k)) * K k (x k) (y k) tk ok (j k))).symm
    rw [hswap]
    have hterm : ∀ k : Fin n,
        (∑ tk : Fin (krausCount k (x k) (y k)),
          ∑ ok : Fin (q k), star (K k (x k) (y k) tk ok (i k)) *
            K k (x k) (y k) tk ok (j k)) =
        if i k = j k then 1 else 0 := by
      intro k
      have hk := congr_fun (congr_fun (hK k (x k) (y k)) (i k)) (j k)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hk
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij]
      have ⟨k0, hk0⟩ : ∃ k : Fin n, i k ≠ j k := by
        by_contra h
        push_neg at h
        exact hij (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (if_neg hk0)
  have henc_psd : ∀ x y : Label, (encodedState x y).PosSemidef := by
    intro x y
    refine Finset.sum_induction _ (fun A : Matrix OutputBasis OutputBasis ℂ => A.PosSemidef) (fun _ _ h1 h2 => h1.add h2)
      Matrix.PosSemidef.zero fun t _ => ?_
    exact hρ.mul_mul_conjTranspose_same (jointK x y t)
  have henc_tr : ∀ x y : Label, Matrix.trace (encodedState x y) = 1 := by
    intro x y
    calc Matrix.trace (encodedState x y)
        = ∑ t, Matrix.trace (jointK x y t * ρ * (jointK x y t).conjTranspose) := by
          simp [encodedState, Matrix.trace_sum]
      _ = ∑ t, Matrix.trace (((jointK x y t).conjTranspose * jointK x y t) * ρ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Matrix.trace ((∑ t, (jointK x y t).conjTranspose * jointK x y t) * ρ) := by
          rw [Finset.sum_mul, Matrix.trace_sum]
      _ = Matrix.trace (1 * ρ) := by rw [hjoint_sum x y]
      _ = 1 := by rw [one_mul, hρtr]
  have hterm_nonneg : ∀ x y b : Label, 0 ≤ (Matrix.trace (encodedState x y * M b)).re :=
    fun x y b => bdb1_trace_mul_nonneg (henc_psd x y) (hM b)
  have hterm_sum_one : ∀ x y : Label,
      (∑ b : Label, (Matrix.trace (encodedState x y * M b)).re) = 1 := by
    intro x y
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hMsum, mul_one, henc_tr x y]
    simp
  have hterm_le_one : ∀ x y b : Label, (Matrix.trace (encodedState x y * M b)).re ≤ 1 := by
    intro x y b
    rw [← hterm_sum_one x y]
    exact Finset.single_le_sum (fun b' _ => hterm_nonneg x y b') (Finset.mem_univ b)
  have hwin_one : ∀ x y : Label,
      (Matrix.trace (encodedState x y * M (winningOutcome x y))).re = 1 := by
    have hcard_label : (Fintype.card Label : ℝ) = (d : ℝ) ^ n := by
      simp [Label, ZMod.card]
    have hsum_eq : (∑ x : Label, ∑ y : Label,
        (Matrix.trace (encodedState x y * M (winningOutcome x y))).re) = (d : ℝ) ^ (2 * n) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) ^ (2 * n) := by positivity
      have hsc : ((d : ℝ) ^ (2 * n))⁻¹ *
          ∑ x : Label, ∑ y : Label,
            (Matrix.trace (encodedState x y * M (winningOutcome x y))).re = 1 := hscore
      have := congr_arg (fun z => (d : ℝ) ^ (2 * n) * z) hsc
      simp only [mul_one] at this
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul] at this
      exact this
    have hsum_one : (∑ x : Label, ∑ y : Label, (1 : ℝ)) = (d : ℝ) ^ (2 * n) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_label]
      rw [← pow_add, two_mul]
    have hdiff : ∑ x : Label, ∑ y : Label,
        (1 - (Matrix.trace (encodedState x y * M (winningOutcome x y))).re) = 0 := by
      simp only [Finset.sum_sub_distrib, hsum_one, hsum_eq, sub_self]
    intro x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ =>
      Finset.sum_nonneg fun y' _ => sub_nonneg.mpr (hterm_le_one x' y' (winningOutcome x' y')))).mp hdiff x (Finset.mem_univ x)
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ =>
      sub_nonneg.mpr (hterm_le_one x y' (winningOutcome x y')))).mp hx y (Finset.mem_univ y)
    linarith
  have hnonwin_zero : ∀ x y b : Label, b ≠ winningOutcome x y →
      (Matrix.trace (encodedState x y * M b)).re = 0 := by
    intro x y b hb
    have hsum := hterm_sum_one x y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (winningOutcome x y)), hwin_one x y] at hsum
    have hrest : ∑ b' ∈ Finset.univ.erase (winningOutcome x y),
        (Matrix.trace (encodedState x y * M b')).re = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hterm_nonneg x y b')).mp hrest b
      (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  have hq_bound : d ^ n ≤ ∏ k : Fin n, q k := by
    have hM_tr_ge : ∀ b : Label, (1 : ℝ) ≤ (Matrix.trace (M b)).re := by
      intro b
      let x : Label := fun k => if k = first then b first else 0
      let y : Label := fun k => if k = first then 0 else b k
      have hwin : winningOutcome x y = b := by
        ext k
        by_cases hk : k = first
        · subst hk
          simp [winningOutcome, x]
        · simp [winningOutcome, hk, y]
      rw [← hwin_one x y, hwin]
      exact bdb1_trace_mul_le_trace (henc_psd x y) (henc_tr x y) (hM b)
    have hsum_le : (d ^ n : ℝ) ≤ (∏ k : Fin n, q k : ℕ) := by
      calc (d ^ n : ℝ)
          = ∑ _b : Label, (1 : ℝ) := by
            simp [Label, ZMod.card]
        _ ≤ ∑ b : Label, (Matrix.trace (M b)).re :=
            Finset.sum_le_sum fun b _ => hM_tr_ge b
        _ = (Matrix.trace (∑ b : Label, M b)).re := by
            rw [← Complex.re_sum, ← Matrix.trace_sum]
        _ = (Matrix.trace (1 : Matrix OutputBasis OutputBasis ℂ)).re := by rw [hMsum]
        _ = (Fintype.card OutputBasis : ℝ) := by
            simp [Matrix.trace]
        _ = (∏ k : Fin n, q k : ℕ) := by
            simp [OutputBasis, Fintype.card_pi, Fintype.card_fin]
    exact_mod_cast hsum_le
  have ha_bound : d ^ n ≤ ∏ k : Fin n, a k := by
    rcases bdb1_exists_conjTranspose_mul_self hρ with ⟨C, hCeq⟩
    have hC_ne : ∃ r0 : InputBasis, (fun j => star (C r0 j)) ≠ 0 := by
      by_contra h
      push_neg at h
      have hC0 : C = 0 := by
        ext r j
        have hr := congr_fun (h r) j
        simpa using hr
      rw [hCeq, hC0, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero] at hρtr
      exact zero_ne_one hρtr
    rcases hC_ne with ⟨r0, hψ_ne⟩
    let ψ : InputBasis → ℂ := fun j => star (C r0 j)
    have hψ_norm_pos : 0 < ∑ j : InputBasis, Complex.normSq (ψ j) := by
      have ⟨j0, hj0⟩ : ∃ j, ψ j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hψ_ne (funext h)
      exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (ψ j))
        ⟨j0, Finset.mem_univ j0, Complex.normSq_pos.mpr hj0⟩
    have hM_kill : ∀ (x y : Label) (t : (k : Fin n) → Fin (krausCount k (x k) (y k))) (b : Label),
        b ≠ winningOutcome x y → Matrix.mulVec (M b) (Matrix.mulVec (jointK x y t) ψ) = 0 := by
      intro x y t b hb
      have htr0 := hnonwin_zero x y b hb
      have hsum_eq : (Matrix.trace (encodedState x y * M b)).re =
          ∑ t' : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
            ∑ r : InputBasis,
              (dotProduct (star (Matrix.mulVec (jointK x y t') (fun j => star (C r j))))
                (Matrix.mulVec (M b) (Matrix.mulVec (jointK x y t') (fun j => star (C r j))))).re := by
        simp only [encodedState, hCeq]
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        have h1 : Matrix.trace (jointK x y t' * (C.conjTranspose * C) * (jointK x y t').conjTranspose * M b) =
            Matrix.trace ((C * (jointK x y t').conjTranspose * M b) * (jointK x y t' * C.conjTranspose)) := by
          calc Matrix.trace (jointK x y t' * (C.conjTranspose * C) * (jointK x y t').conjTranspose * M b)
              = Matrix.trace ((jointK x y t' * C.conjTranspose) * (C * (jointK x y t').conjTranspose * M b)) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.trace ((C * (jointK x y t').conjTranspose * M b) * (jointK x y t' * C.conjTranspose)) :=
                Matrix.trace_mul_comm _ _
        rw [h1, Matrix.trace]
        simp only [Matrix.diag_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        let v : OutputBasis → ℂ := Matrix.mulVec (jointK x y t') (fun j => star (C r j))
        have hv1 : ∀ o, (jointK x y t' * C.conjTranspose) o r = v o := by
          intro o; simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        have hv2 : ∀ o, (C * (jointK x y t').conjTranspose) r o = star (v o) := by
          intro o
          simp only [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        change ((C * (jointK x y t').conjTranspose * M b) * (jointK x y t' * C.conjTranspose)) r r =
            dotProduct (star v) (Matrix.mulVec (M b) v)
        simp only [Matrix.mul_apply, dotProduct, Pi.star_apply, Matrix.mulVec, hv1, hv2,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o1 _ => Finset.sum_congr rfl fun o2 _ => by ring
      rw [hsum_eq] at htr0
      have hnn : ∀ t' r, 0 ≤ (dotProduct (star (Matrix.mulVec (jointK x y t') (fun j => star (C r j))))
          (Matrix.mulVec (M b) (Matrix.mulVec (jointK x y t') (fun j => star (C r j))))).re := by
        intro t' r
        exact (hM b).re_dotProduct_nonneg (Matrix.mulVec (jointK x y t') (fun j => star (C r j)))
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
        Finset.sum_nonneg fun r _ => hnn t' r)).mp htr0 t (Finset.mem_univ t)
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnn t r)).mp ht0 r0 (Finset.mem_univ r0)
      exact bdb1_mulVec_eq_zero_of_quad_re_zero (hM b) hr0
    have hM_fix : ∀ (x y : Label) (t : (k : Fin n) → Fin (krausCount k (x k) (y k))),
        Matrix.mulVec (M (winningOutcome x y)) (Matrix.mulVec (jointK x y t) ψ) =
          Matrix.mulVec (jointK x y t) ψ := by
      intro x y t
      have hsum : (∑ b : Label, Matrix.mulVec (M b) (Matrix.mulVec (jointK x y t) ψ)) =
          Matrix.mulVec (jointK x y t) ψ := by
        rw [← Matrix.sum_mulVec, hMsum, Matrix.one_mulVec]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (winningOutcome x y))] at hsum
      have hzero : ∑ b ∈ Finset.univ.erase (winningOutcome x y),
          Matrix.mulVec (M b) (Matrix.mulVec (jointK x y t) ψ) = 0 := by
        refine Finset.sum_eq_zero fun b hb => hM_kill x y t b (Finset.mem_erase.mp hb).1
      rw [hzero, add_zero] at hsum
      exact hsum
    have hda : ∀ k : Fin n, d ≤ a k := by
      intro k
      let ok0 : Fin (q k) := ⟨0, (hq k).1⟩
      let φ : ((m : Fin n) → Fin (krausCount m 0 0)) → Fin (a k) → OutputBasis → ℂ :=
        fun t0 r o =>
          ∑ j : InputBasis, if j k = r then
            (∏ m ∈ Finset.univ.erase k, K m 0 0 (t0 m) (o m) (j m)) * ψ j
          else 0
      have ht0_exists : ∃ t0 : ((m : Fin n) → Fin (krausCount m 0 0)),
          0 < ∑ o ∈ Finset.univ.filter (fun o : OutputBasis => o k = ok0),
                ∑ r : Fin (a k), Complex.normSq (φ t0 r o) := by
        have htot : (∑ t : ((m : Fin n) → Fin (krausCount m 0 0)),
            ∑ o : OutputBasis, Complex.normSq ((Matrix.mulVec (jointK 0 0 t) ψ) o)) =
            ∑ j : InputBasis, Complex.normSq (ψ j) := by
          have h1 : (∑ t : ((m : Fin n) → Fin (krausCount m 0 0)),
              dotProduct (star (Matrix.mulVec (jointK 0 0 t) ψ)) (Matrix.mulVec (jointK 0 0 t) ψ)) =
              dotProduct (star ψ) ψ := by
            calc ∑ t, dotProduct (star (Matrix.mulVec (jointK 0 0 t) ψ)) (Matrix.mulVec (jointK 0 0 t) ψ)
                = ∑ t, dotProduct (star ψ) (Matrix.mulVec ((jointK 0 0 t).conjTranspose * jointK 0 0 t) ψ) := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
              _ = dotProduct (star ψ) (Matrix.mulVec (∑ t, (jointK 0 0 t).conjTranspose * jointK 0 0 t) ψ) := by
                  rw [Matrix.sum_mulVec, dotProduct_sum]
              _ = dotProduct (star ψ) ψ := by rw [hjoint_sum 0 0, Matrix.one_mulVec]
          have hre := congr_arg Complex.re h1
          simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
          convert hre using 1
          · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun o _ => ?_
            simp [Complex.mul_re, Complex.normSq_apply]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.mul_re, Complex.normSq_apply]
        have hpos : 0 < ∑ t : ((m : Fin n) → Fin (krausCount m 0 0)),
            ∑ o : OutputBasis, Complex.normSq ((Matrix.mulVec (jointK 0 0 t) ψ) o) := by
          rw [htot]; exact hψ_norm_pos
        have ⟨t0, _, ht0_pos⟩ := bdb1_exists_pos_of_sum_pos hpos
        refine ⟨t0, ?_⟩
        have ⟨o0, _, ho0_pos⟩ := bdb1_exists_pos_of_sum_pos ht0_pos
        have hne0 : (Matrix.mulVec (jointK 0 0 t0) ψ) o0 ≠ 0 := Complex.normSq_pos.mp ho0_pos
        have hexp : (Matrix.mulVec (jointK 0 0 t0) ψ) o0 =
            ∑ r : Fin (a k), K k 0 0 (t0 k) (o0 k) r * φ t0 r (Function.update o0 k ok0) := by
          simp only [Matrix.mulVec, dotProduct, jointK, φ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq Finset.univ (j k)]
          simp only [Finset.mem_univ, ite_true]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have hprod_eq : (∏ m ∈ Finset.univ.erase k, K m 0 0 (t0 m) (Function.update o0 k ok0 m) (j m)) =
              ∏ m ∈ Finset.univ.erase k, K m 0 0 (t0 m) (o0 m) (j m) := by
            refine Finset.prod_congr rfl fun m hm => ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
          rw [hprod_eq, ← mul_assoc]
          rfl
        have ⟨r1, hr1⟩ : ∃ r : Fin (a k), φ t0 r (Function.update o0 k ok0) ≠ 0 := by
          by_contra h
          push_neg at h
          apply hne0
          rw [hexp]
          exact Finset.sum_eq_zero fun r _ => by rw [h r, mul_zero]
        refine Finset.sum_pos' (fun o _ => Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _)
          ⟨Function.update o0 k ok0, ?_, ?_⟩
        · simp [Function.update_self]
        · exact Finset.sum_pos' (fun r _ => Complex.normSq_nonneg _)
            ⟨r1, Finset.mem_univ r1, Complex.normSq_pos.mpr hr1⟩
      rcases ht0_exists with ⟨t0, hφ_pos⟩
      let xuv : ZMod d × ZMod d → Label := fun p => Function.update 0 k p.1
      let yuv : ZMod d × ZMod d → Label := fun p => Function.update 0 k p.2
      have hw_exists : ∀ p : ZMod d × ZMod d,
          ∃ tk : Fin (krausCount k p.1 p.2),
            (let t : (m : Fin n) → Fin (krausCount m (xuv p m) (yuv p m)) := fun m =>
              if hm : m = k then
                cast (by subst hm; simp [xuv, yuv]) tk
              else
                cast (by simp [xuv, yuv, hm]) (t0 m)
            Matrix.mulVec (jointK (xuv p) (yuv p) t) ψ ≠ 0) := by
        intro p
        let tOf : Fin (krausCount k p.1 p.2) → (m : Fin n) → Fin (krausCount m (xuv p m) (yuv p m)) :=
          fun tk m =>
            if hm : m = k then
              cast (by subst hm; simp [xuv, yuv]) tk
            else
              cast (by simp [xuv, yuv, hm]) (t0 m)
        have hexp : ∀ tk o, (Matrix.mulVec (jointK (xuv p) (yuv p) (tOf tk)) ψ) o =
            ∑ r : Fin (a k), K k p.1 p.2 tk (o k) r * φ t0 r o := by
          intro tk o
          simp only [Matrix.mulVec, dotProduct, jointK, φ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq Finset.univ (j k)]
          simp only [Finset.mem_univ, ite_true]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have hk_eq : K k (xuv p k) (yuv p k) (tOf tk k) (o k) (j k) =
              K k p.1 p.2 tk (o k) (j k) := by
            simp only [tOf, dif_pos rfl]
            exact congr_fun (congr_fun (bdb1_K_cast (K k)
              (by simp [xuv]) (by simp [yuv]) tk) (o k)) (j k)
          have hm_eq : (∏ m ∈ Finset.univ.erase k,
              K m (xuv p m) (yuv p m) (tOf tk m) (o m) (j m)) =
              ∏ m ∈ Finset.univ.erase k, K m 0 0 (t0 m) (o m) (j m) := by
            refine Finset.prod_congr rfl fun m hm => ?_
            have hne : m ≠ k := (Finset.mem_erase.mp hm).1
            simp only [tOf, dif_neg hne]
            exact congr_fun (congr_fun (bdb1_K_cast (K m)
              (by simp [xuv, hne]) (by simp [yuv, hne]) (t0 m)) (o m)) (j m)
          rw [hk_eq, hm_eq, mul_assoc]
        have hsum_norm : (∑ tk : Fin (krausCount k p.1 p.2),
            ∑ o : OutputBasis, Complex.normSq ((Matrix.mulVec (jointK (xuv p) (yuv p) (tOf tk)) ψ) o)) =
            ∑ o ∈ Finset.univ.filter (fun o : OutputBasis => o k = ok0),
              ∑ r : Fin (a k), Complex.normSq (φ t0 r o) := by
          have hφ_indep : ∀ o s r, φ t0 r (Function.update o k s) = φ t0 r o := by
            intro o s r
            simp only [φ]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · congr 1
              refine Finset.prod_congr rfl fun m hm => ?_
              rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
            · rfl
          have hsplit : ∀ f : OutputBasis → ℝ,
              (∑ o : OutputBasis, f o) =
              ∑ o ∈ Finset.univ.filter (fun o : OutputBasis => o k = ok0),
                ∑ s : Fin (q k), f (Function.update o k s) := by
            intro f
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun o _ => ⟨Function.update o k ok0, o k⟩) ?_ ?_ ?_ ?_
            · intro o _
              simp [Function.update_self]
            · intro o1 _ o2 _ h
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              funext m
              by_cases hm : m = k
              · subst hm; exact h.2
              · have := congr_fun h.1 m
                simpa [Function.update_of_ne hm] using this
            · intro ⟨o, s⟩ hmem
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              refine ⟨Function.update o k s, Finset.mem_univ _, ?_⟩
              refine Sigma.ext ?_ (heq_of_eq ?_)
              · dsimp only
                rw [Function.update_idem, Function.update_eq_self_iff]
                exact hmem.1.symm
              · simp [Function.update_self]
            · intro o _
              simp [Function.update_idem, Function.update_eq_self]
          simp_rw [hsplit]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun o _ => ?_
          have hv : (∑ tk : Fin (krausCount k p.1 p.2),
              ∑ s : Fin (q k),
                Complex.normSq ((Matrix.mulVec (jointK (xuv p) (yuv p) (tOf tk)) ψ) (Function.update o k s))) =
              (∑ tk : Fin (krausCount k p.1 p.2),
                dotProduct (star (Matrix.mulVec (K k p.1 p.2 tk) (fun r => φ t0 r o)))
                  (Matrix.mulVec (K k p.1 p.2 tk) (fun r => φ t0 r o))).re := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun tk _ => ?_
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hexp tk (Function.update o k s), Function.update_self]
            simp_rw [hφ_indep o s]
            simp only [Matrix.mulVec, dotProduct]
            have hns : ∀ z : ℂ, Complex.normSq z = (star z * z).re := fun z => by
              simp [Complex.mul_re, Complex.normSq_apply]
            exact hns _
          -- done
          rw [hv]
          have h2 : (∑ tk : Fin (krausCount k p.1 p.2),
              dotProduct (star (Matrix.mulVec (K k p.1 p.2 tk) (fun r => φ t0 r o)))
                (Matrix.mulVec (K k p.1 p.2 tk) (fun r => φ t0 r o))) =
              dotProduct (star (fun r => φ t0 r o)) (fun r => φ t0 r o) := by
            calc ∑ tk, dotProduct (star (Matrix.mulVec (K k p.1 p.2 tk) (fun r => φ t0 r o)))
                    (Matrix.mulVec (K k p.1 p.2 tk) (fun r => φ t0 r o))
                = ∑ tk, dotProduct (star (fun r => φ t0 r o))
                    (Matrix.mulVec ((K k p.1 p.2 tk).conjTranspose * K k p.1 p.2 tk) (fun r => φ t0 r o)) := by
                  refine Finset.sum_congr rfl fun tk _ => ?_
                  symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
              _ = dotProduct (star (fun r => φ t0 r o))
                    (Matrix.mulVec (∑ tk, (K k p.1 p.2 tk).conjTranspose * K k p.1 p.2 tk) (fun r => φ t0 r o)) := by
                  rw [Matrix.sum_mulVec, dotProduct_sum]
              _ = dotProduct (star (fun r => φ t0 r o)) (fun r => φ t0 r o) := by
                  rw [hK k p.1 p.2, Matrix.one_mulVec]
          rw [h2]
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Complex.mul_re, Complex.normSq_apply]
        have hpos : 0 < ∑ tk : Fin (krausCount k p.1 p.2),
            ∑ o : OutputBasis, Complex.normSq ((Matrix.mulVec (jointK (xuv p) (yuv p) (tOf tk)) ψ) o) := by
          rw [hsum_norm]; exact hφ_pos
        have ⟨tk, _, htk_pos⟩ := bdb1_exists_pos_of_sum_pos hpos
        have ⟨o, _, ho_pos⟩ := bdb1_exists_pos_of_sum_pos htk_pos
        refine ⟨tk, fun hzero => ?_⟩
        have := congr_fun hzero o
        simp only [Pi.zero_apply] at this
        rw [this, Complex.normSq_zero] at ho_pos
        exact lt_irrefl 0 ho_pos
      choose tkOf htk_ne using hw_exists
      let tOf : (p : ZMod d × ZMod d) → (m : Fin n) → Fin (krausCount m (xuv p m) (yuv p m)) :=
        fun p m =>
          if hm : m = k then
            cast (by subst hm; simp [xuv, yuv]) (tkOf p)
          else
            cast (by simp [xuv, yuv, hm]) (t0 m)
      let wOf : ZMod d × ZMod d → (OutputBasis → ℂ) := fun p =>
        Matrix.mulVec (jointK (xuv p) (yuv p) (tOf p)) ψ
      have hw_ne : ∀ p, wOf p ≠ 0 := htk_ne
      have hwin_inj : Function.Injective (fun p : ZMod d × ZMod d => winningOutcome (xuv p) (yuv p)) := by
        intro p1 p2 heq
        have h1 : p1.1 = p2.1 := by
          have hfirst := congr_fun heq first
          simp only [winningOutcome, ite_true, xuv] at hfirst
          have hsum : ∀ u : ZMod d, ∑ i : Fin n, Function.update (0 : Label) k u i = u := by
            intro u
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
            have hz : ∑ i ∈ Finset.univ.erase k, Function.update (0 : Label) k u i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]; rfl
            rw [hz, add_zero]
          rw [hsum p1.1, hsum p2.1] at hfirst
          exact hfirst
        have h2 : p1.2 = p2.2 := by
          by_cases hk : k = first
          · let k1 : Fin n := ⟨1, hn⟩
            have hk1 : k1 ≠ first := by
              intro h; exact absurd (congr_arg Fin.val h) (by norm_num)
            have hk1_eq := congr_fun heq k1
            simp only [winningOutcome, if_neg hk1, yuv, hk] at hk1_eq
            rw [Function.update_of_ne hk1, Function.update_of_ne hk1,
              Function.update_self, Function.update_self] at hk1_eq
            simp only [Pi.zero_apply, zero_sub, neg_inj] at hk1_eq
            exact hk1_eq
          · have hk_eq := congr_fun heq k
            simp only [winningOutcome, if_neg hk, yuv] at hk_eq
            rw [Function.update_self, Function.update_self,
              Function.update_of_ne (Ne.symm hk), Function.update_of_ne (Ne.symm hk)] at hk_eq
            simp only [Pi.zero_apply, sub_zero] at hk_eq
            exact hk_eq
        exact Prod.ext h1 h2
      have hw_li : LinearIndependent ℂ wOf := by
        rw [Fintype.linearIndependent_iff]
        intro c hc p0
        have hmul : Matrix.mulVec (M (winningOutcome (xuv p0) (yuv p0))) (∑ p, c p • wOf p) = 0 := by
          rw [hc, Matrix.mulVec_zero]
        rw [Matrix.mulVec_sum] at hmul
        have hsimp : ∑ p : ZMod d × ZMod d,
            Matrix.mulVec (M (winningOutcome (xuv p0) (yuv p0))) (c p • wOf p) =
            c p0 • wOf p0 := by
          rw [Finset.sum_eq_single p0]
          · rw [Matrix.mulVec_smul, hM_fix (xuv p0) (yuv p0) (tOf p0)]
          · intro p _ hp
            rw [Matrix.mulVec_smul,
              hM_kill (xuv p) (yuv p) (tOf p) (winningOutcome (xuv p0) (yuv p0))
                (fun h => hp (hwin_inj h.symm)),
              smul_zero]
          · intro h; exact absurd (Finset.mem_univ p0) h
        rw [hsimp] at hmul
        exact (smul_eq_zero.mp hmul).resolve_right (hw_ne p0)
      let basisVec : Fin (q k) × Fin (a k) → (OutputBasis → ℂ) :=
        fun sr o => if o k = sr.1 then φ t0 sr.2 o else 0
      let S : Submodule ℂ (OutputBasis → ℂ) := Submodule.span ℂ (Set.range basisVec)
      have hw_mem : ∀ p : ZMod d × ZMod d, wOf p ∈ S := by
        intro p
        have hrepr : wOf p = ∑ sr : Fin (q k) × Fin (a k),
            K k p.1 p.2 (tkOf p) sr.1 sr.2 • basisVec sr := by
          ext o
          simp only [wOf, Matrix.mulVec, dotProduct, jointK, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, basisVec]
          rw [Fintype.sum_prod_type]
          have hrhs : (∑ s : Fin (q k), ∑ r : Fin (a k),
              K k p.1 p.2 (tkOf p) s r * if o k = s then φ t0 r o else 0) =
              ∑ r : Fin (a k), K k p.1 p.2 (tkOf p) (o k) r * φ t0 r o := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [hrhs]
          simp only [φ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq Finset.univ (j k)]
          simp only [Finset.mem_univ, ite_true]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have hk_eq : K k (xuv p k) (yuv p k) (tOf p k) (o k) (j k) =
              K k p.1 p.2 (tkOf p) (o k) (j k) := by
            simp only [tOf, dif_pos rfl]
            exact congr_fun (congr_fun (bdb1_K_cast (K k)
              (by simp [xuv]) (by simp [yuv]) (tkOf p)) (o k)) (j k)
          have hm_eq : (∏ m ∈ Finset.univ.erase k,
              K m (xuv p m) (yuv p m) (tOf p m) (o m) (j m)) =
              ∏ m ∈ Finset.univ.erase k, K m 0 0 (t0 m) (o m) (j m) := by
            refine Finset.prod_congr rfl fun m hm => ?_
            have hne : m ≠ k := (Finset.mem_erase.mp hm).1
            simp only [tOf, dif_neg hne]
            exact congr_fun (congr_fun (bdb1_K_cast (K m)
              (by simp [xuv, hne]) (by simp [yuv, hne]) (t0 m)) (o m)) (j m)
          rw [hk_eq, hm_eq, mul_assoc]
        rw [hrepr]
        refine Submodule.sum_mem S fun sr _ => Submodule.smul_mem S _ ?_
        exact Submodule.subset_span ⟨sr, rfl⟩
      let wS : ZMod d × ZMod d → S := fun p => ⟨wOf p, hw_mem p⟩
      have hwS_li : LinearIndependent ℂ wS := by
        exact LinearIndependent.of_comp S.subtype hw_li
      have hcard_le : Fintype.card (ZMod d × ZMod d) ≤ Module.finrank ℂ S :=
        hwS_li.fintype_card_le_finrank
      have hfinrank_le : Module.finrank ℂ S ≤ Fintype.card (Fin (q k) × Fin (a k)) := by
        have h := finrank_span_le_card (R := ℂ) (Set.range basisVec)
        rw [Set.toFinset_card] at h
        exact le_trans h (Fintype.card_range_le basisVec)
      have hdd_le : d * d ≤ q k * a k := by
        have h1 := le_trans hcard_le hfinrank_le
        simpa [ZMod.card] using h1
      have hq_le : q k * a k ≤ d * a k := Nat.mul_le_mul_right (a k) (hq k).2
      have hd_pos : 0 < d := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hd
      exact Nat.le_of_mul_le_mul_left (le_trans hdd_le hq_le) hd_pos
    calc d ^ n
        = ∏ _k : Fin n, d := by simp
      _ ≤ ∏ k : Fin n, a k := Finset.prod_le_prod' fun k _ => hda k
  exact ⟨ha_bound, hq_bound⟩
