import Target

private lemma toEuclideanLin_eigenvectorBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  ext r
  have h1 := congr_fun (hA.mulVec_eigenvectorBasis j) r
  simpa [Matrix.toEuclideanLin, Complex.real_smul] using h1

private lemma isHermitian_rayleigh_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (inner ℂ v (Matrix.toEuclideanLin (B - A) v)).re ≤
      Finset.univ.sum (fun r : ι => Finset.univ.sum (fun c : ι => ‖(B - A) r c‖)) := by
  have hcoord : ∀ r : ι, ‖v.ofLp r‖ ≤ 1 := by
    intro r
    have h1 : ‖v.ofLp r‖ ≤ ‖v‖ := PiLp.norm_apply_le v r
    linarith
  have hinner :
      inner ℂ v (Matrix.toEuclideanLin (B - A) v) =
        Finset.univ.sum (fun r : ι =>
          Finset.univ.sum (fun c : ι =>
            star (v.ofLp r) * (B - A) r c * v.ofLp c)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have happly : ((Matrix.toEuclideanLin (B - A)) v).ofLp r =
        Finset.univ.sum (fun c : ι => (B - A) r c * v.ofLp c) := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [happly, RCLike.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [mul_comm, mul_left_comm, mul_assoc]
  rw [hinner]
  calc
    (Finset.univ.sum (fun r : ι =>
      Finset.univ.sum (fun c : ι => star (v.ofLp r) * (B - A) r c * v.ofLp c))).re
      ≤ ‖Finset.univ.sum (fun r : ι =>
          Finset.univ.sum (fun c : ι => star (v.ofLp r) * (B - A) r c * v.ofLp c))‖ :=
        Complex.re_le_norm _
    _ ≤ Finset.univ.sum (fun r : ι =>
          ‖Finset.univ.sum (fun c : ι => star (v.ofLp r) * (B - A) r c * v.ofLp c)‖) :=
        norm_sum_le _ _
    _ ≤ Finset.univ.sum (fun r : ι =>
          Finset.univ.sum (fun c : ι => ‖star (v.ofLp r) * (B - A) r c * v.ofLp c‖)) := by
        refine Finset.sum_le_sum fun r _ => norm_sum_le _ _
    _ ≤ Finset.univ.sum (fun r : ι =>
          Finset.univ.sum (fun c : ι => ‖(B - A) r c‖)) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        have hc : 0 ≤ ‖v.ofLp c‖ := norm_nonneg _
        have hm : 0 ≤ ‖(B - A) r c‖ := norm_nonneg _
        have h1 : ‖v.ofLp r‖ * ‖(B - A) r c‖ ≤ 1 * ‖(B - A) r c‖ :=
          mul_le_mul_of_nonneg_right (hcoord r) hm
        have h2 : ‖v.ofLp r‖ * ‖(B - A) r c‖ * ‖v.ofLp c‖ ≤ (1 * ‖(B - A) r c‖) * 1 :=
          mul_le_mul h1 (hcoord c) hc (by linarith)
        linarith

private lemma isHermitian_inner_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ ι) :
    (inner ℂ u (Matrix.toEuclideanLin A u)).re =
      Finset.univ.sum (fun i : ι => hA.eigenvalues i * ‖hA.eigenvectorBasis.repr u i‖ ^ 2) := by
  let bA := hA.eigenvectorBasis
  have hexp : Matrix.toEuclideanLin A u =
      Finset.univ.sum (fun i : ι =>
        (bA.repr u i * (hA.eigenvalues i : ℂ)) • bA i) := by
    conv_lhs => rw [← bA.sum_repr' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis_apply hA i, smul_smul,
      OrthonormalBasis.repr_apply_apply]
  have hinner :
      inner ℂ u (Matrix.toEuclideanLin A u) =
        Finset.univ.sum (fun i : ι =>
          ((hA.eigenvalues i * ‖bA.repr u i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hexp, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    have hconj : inner ℂ u (bA i) = (starRingEnd ℂ) (bA.repr u i) := by
      rw [OrthonormalBasis.repr_apply_apply, inner_conj_symm]
    rw [hconj]
    have hsq : bA.repr u i * (starRingEnd ℂ) (bA.repr u i) = ((‖bA.repr u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    calc
      bA.repr u i * (hA.eigenvalues i : ℂ) * (starRingEnd ℂ) (bA.repr u i)
        = (hA.eigenvalues i : ℂ) * (bA.repr u i * (starRingEnd ℂ) (bA.repr u i)) := by ring
      _ = (hA.eigenvalues i : ℂ) * ((‖bA.repr u i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
      _ = (hA.eigenvalues i : ℂ) * (‖bA.repr u i‖ : ℂ) ^ 2 := by push_cast; rfl
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

private lemma eigenvalues₀_le_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ k ≤ hA.eigenvalues₀ k +
      Finset.univ.sum (fun r : ι => Finset.univ.sum (fun c : ι => ‖(B - A) r c‖)) := by
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let bA := hA.eigenvectorBasis
  let bB := hB.eigenvectorBasis
  let S_B : Finset (Fin (Fintype.card ι)) := Finset.univ.filter (fun j => j ≤ k)
  let S_A : Finset (Fin (Fintype.card ι)) := Finset.univ.filter (fun j => k ≤ j)
  let U : Submodule ℂ (EuclideanSpace ℂ ι) :=
    Submodule.span ℂ (Set.range (fun j : S_B => bB (e.symm j.val)))
  let V : Submodule ℂ (EuclideanSpace ℂ ι) :=
    Submodule.span ℂ (Set.range (fun j : S_A => bA (e.symm j.val)))
  have hU_dim : Module.finrank ℂ U = S_B.card := by
    have hli : LinearIndependent ℂ (fun j : S_B => bB (e.symm j.val)) :=
      bB.orthonormal.linearIndependent.comp (fun j : S_B => e.symm j.val)
        (fun x y h => Subtype.ext (e.symm.injective h))
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hV_dim : Module.finrank ℂ V = S_A.card := by
    have hli : LinearIndependent ℂ (fun j : S_A => bA (e.symm j.val)) :=
      bA.orthonormal.linearIndependent.comp (fun j : S_A => e.symm j.val)
        (fun x y h => Subtype.ext (e.symm.injective h))
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hcard_sum : Fintype.card ι < S_B.card + S_A.card := by
    have h1 : S_B.card = k.val + 1 := by
      have : S_B = Finset.Iic k := by ext j; simp [S_B]
      rw [this, Fin.card_Iic]
    have h2 : S_A.card = Fintype.card ι - k.val := by
      have : S_A = Finset.Ici k := by ext j; simp [S_A]
      rw [this, Fin.card_Ici]
    omega
  have hinf_pos : 0 < Module.finrank ℂ (U ⊓ V : Submodule ℂ (EuclideanSpace ℂ ι)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hsup : Module.finrank ℂ (U ⊔ V : Submodule ℂ (EuclideanSpace ℂ ι)) ≤
        Module.finrank ℂ (EuclideanSpace ℂ ι) := Submodule.finrank_le _
    have hfull : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
      finrank_euclideanSpace
    omega
  have hne : (U ⊓ V : Submodule ℂ (EuclideanSpace ℂ ι)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨v, hvUV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : EuclideanSpace ℂ ι := (‖v‖⁻¹ : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hv0)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
  have huU : u ∈ U := Submodule.smul_mem U _ hvUV.1
  have huV : u ∈ V := Submodule.smul_mem V _ hvUV.2
  have hBu : hB.eigenvalues₀ k ≤ (inner ℂ u (Matrix.toEuclideanLin B u)).re := by
    have hzero : ∀ i : ι, ¬ (e i ≤ k) → bB.repr u i = 0 := by
      intro i hi
      have horth : ∀ w ∈ U, inner ℂ (bB i) w = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro x ⟨j, rfl⟩
          have hne_ij : i ≠ e.symm j.val := by
            intro heq
            apply hi
            rw [heq, Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp j.property).2
          exact bB.orthonormal.2 hne_ij
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      rw [OrthonormalBasis.repr_apply_apply]
      exact horth u huU
    have hsum_norm : Finset.univ.sum (fun i : ι => ‖bB.repr u i‖ ^ 2) = 1 := by
      have h1 : ‖bB.repr u‖ ^ 2 = 1 := by
        rw [LinearIsometryEquiv.norm_map, hu_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa using h1
    rw [isHermitian_inner_eq_sum_eigenvalues hB u]
    calc
      hB.eigenvalues₀ k = hB.eigenvalues₀ k * Finset.univ.sum (fun i : ι => ‖bB.repr u i‖ ^ 2) := by
        rw [hsum_norm, mul_one]
      _ = Finset.univ.sum (fun i : ι => hB.eigenvalues₀ k * ‖bB.repr u i‖ ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ Finset.univ.sum (fun i : ι => hB.eigenvalues i * ‖bB.repr u i‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : e i ≤ k
        · have hle : hB.eigenvalues₀ k ≤ hB.eigenvalues i := hB.eigenvalues₀_antitone hi
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · rw [hzero i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hAu : (inner ℂ u (Matrix.toEuclideanLin A u)).re ≤ hA.eigenvalues₀ k := by
    have hzero : ∀ i : ι, ¬ (k ≤ e i) → bA.repr u i = 0 := by
      intro i hi
      have horth : ∀ w ∈ V, inner ℂ (bA i) w = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro x ⟨j, rfl⟩
          have hne_ij : i ≠ e.symm j.val := by
            intro heq
            apply hi
            rw [heq, Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp j.property).2
          exact bA.orthonormal.2 hne_ij
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      rw [OrthonormalBasis.repr_apply_apply]
      exact horth u huV
    have hsum_norm : Finset.univ.sum (fun i : ι => ‖bA.repr u i‖ ^ 2) = 1 := by
      have h1 : ‖bA.repr u‖ ^ 2 = 1 := by
        rw [LinearIsometryEquiv.norm_map, hu_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa using h1
    rw [isHermitian_inner_eq_sum_eigenvalues hA u]
    calc
      Finset.univ.sum (fun i : ι => hA.eigenvalues i * ‖bA.repr u i‖ ^ 2)
        ≤ Finset.univ.sum (fun i : ι => hA.eigenvalues₀ k * ‖bA.repr u i‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : k ≤ e i
          · have hle : hA.eigenvalues i ≤ hA.eigenvalues₀ k := hA.eigenvalues₀_antitone hi
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · rw [hzero i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      _ = hA.eigenvalues₀ k * Finset.univ.sum (fun i : ι => ‖bA.repr u i‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = hA.eigenvalues₀ k := by rw [hsum_norm, mul_one]
  have hdiff :
      (inner ℂ u (Matrix.toEuclideanLin B u)).re - (inner ℂ u (Matrix.toEuclideanLin A u)).re =
        (inner ℂ u (Matrix.toEuclideanLin (B - A) u)).re := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  have hbd := isHermitian_rayleigh_bound A B u hu_norm
  linarith

private lemma continuous_eigenvalues₀_self_mul_conjTranspose
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (k : Fin (Fintype.card α)) :
    Continuous (fun R : Matrix α β ℂ =>
      let _ : PartialOrder ℂ := Complex.partialOrder
      let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
      R.posSemidef_self_mul_conjTranspose.isHermitian.eigenvalues₀ k) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  rw [continuous_iff_continuousAt]
  intro R
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : Matrix α β ℂ → Matrix α α ℂ := fun X => X * X.conjTranspose
  have hMcont : Continuous M := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine continuous_finsetSum _ fun t _ => ?_
    have h1 : Continuous (fun X : Matrix α β ℂ => X i t) :=
      (continuous_apply t).comp (continuous_apply i)
    have h2 : Continuous (fun X : Matrix α β ℂ => star (X j t)) :=
      Complex.continuous_conj.comp ((continuous_apply t).comp (continuous_apply j))
    exact h1.mul h2
  have hsum_cont : Continuous (fun X : Matrix α β ℂ =>
      Finset.univ.sum (fun r : α => Finset.univ.sum (fun c : α => ‖(M X - M R) r c‖))) :=
    continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun c _ =>
      continuous_norm.comp ((continuous_apply c).comp ((continuous_apply r).comp
        (hMcont.sub continuous_const)))
  have hopen : IsOpen {X : Matrix α β ℂ |
      Finset.univ.sum (fun r : α => Finset.univ.sum (fun c : α => ‖(M X - M R) r c‖)) < ε} :=
    isOpen_lt hsum_cont continuous_const
  have hmem : R ∈ {X : Matrix α β ℂ |
      Finset.univ.sum (fun r : α => Finset.univ.sum (fun c : α => ‖(M X - M R) r c‖)) < ε} := by
    simpa using hε
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun X hX => ?_
  have h1 := eigenvalues₀_le_add R.posSemidef_self_mul_conjTranspose.isHermitian
    X.posSemidef_self_mul_conjTranspose.isHermitian k
  have h2 := eigenvalues₀_le_add X.posSemidef_self_mul_conjTranspose.isHermitian
    R.posSemidef_self_mul_conjTranspose.isHermitian k
  have hsym : Finset.univ.sum (fun r : α => Finset.univ.sum (fun c : α => ‖(M R - M X) r c‖)) =
      Finset.univ.sum (fun r : α => Finset.univ.sum (fun c : α => ‖(M X - M R) r c‖)) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [show (M R - M X) r c = -((M X - M R) r c) by simp, norm_neg]
  have hX' : Finset.univ.sum (fun r : α => Finset.univ.sum (fun c : α =>
      ‖(X * X.conjTranspose - R * R.conjTranspose) r c‖)) < ε := hX
  dsimp only [M] at hsym
  change dist _ _ < ε
  dsimp only
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma isCompact_density {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact {ρ : Matrix ι ι ℂ |
      let _ : PartialOrder ℂ := Complex.partialOrder
      ρ.PosSemidef ∧ ρ.trace = 1} := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let box : Set (Matrix ι ι ℂ) :=
    Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed {ρ : Matrix ι ι ℂ | ρ.PosSemidef ∧ ρ.trace = 1} := by
    have h1 : IsClosed {ρ : Matrix ι ι ℂ | ρ.PosSemidef} := by
      have heq : {ρ : Matrix ι ι ℂ | ρ.PosSemidef} =
          (⋂ i : ι, ⋂ j : ι, {ρ : Matrix ι ι ℂ | star (ρ j i) = ρ i j}) ∩
          ⋂ x : ι → ℂ, {ρ : Matrix ι ι ℂ |
            (star x ⬝ᵥ ρ.mulVec x).im = 0 ∧ 0 ≤ (star x ⬝ᵥ ρ.mulVec x).re} := by
        ext ρ
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
        constructor
        · rintro ⟨hh, hpos⟩
          refine ⟨fun i j => congr_fun (congr_fun hh i) j, fun x => ?_⟩
          have hx := hpos x
          rw [Complex.le_def] at hx
          exact ⟨hx.2.symm, hx.1⟩
        · rintro ⟨hh, hpos⟩
          refine ⟨?_, fun x => ?_⟩
          · ext i j; exact hh i j
          · rw [Complex.le_def]
            exact ⟨(hpos x).2, (hpos x).1.symm⟩
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_eq (Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j)))
            ((continuous_apply j).comp (continuous_apply i)))
        (isClosed_iInter fun x => IsClosed.inter ?_ ?_)
      · have hcont : Continuous (fun ρ : Matrix ι ι ℂ => star x ⬝ᵥ ρ.mulVec x) := by
          refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
          refine continuous_finsetSum _ fun j _ => ?_
          have h1 : Continuous (fun ρ : Matrix ι ι ℂ => ρ i j) :=
            (continuous_apply j).comp (continuous_apply i)
          exact h1.mul continuous_const
        exact isClosed_eq (Complex.continuous_im.comp hcont) continuous_const
      · have hcont : Continuous (fun ρ : Matrix ι ι ℂ => star x ⬝ᵥ ρ.mulVec x) := by
          refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
          refine continuous_finsetSum _ fun j _ => ?_
          have h1 : Continuous (fun ρ : Matrix ι ι ℂ => ρ i j) :=
            (continuous_apply j).comp (continuous_apply i)
          exact h1.mul continuous_const
        exact isClosed_le continuous_const (Complex.continuous_re.comp hcont)
    have h2 : IsClosed {ρ : Matrix ι ι ℂ | ρ.trace = 1} := by
      have hcont : Continuous (fun ρ : Matrix ι ι ℂ => ρ.trace) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact isClosed_eq hcont continuous_const
    exact h1.inter h2
  have hsub : {ρ : Matrix ι ι ℂ | ρ.PosSemidef ∧ ρ.trace = 1} ⊆ box := by
    intro ρ hρ i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp hρ.1
    have hdiag_nonneg : ∀ k : ι, 0 ≤ (ρ k k).re ∧ (ρ k k).im = 0 := by
      intro k
      have hk := hpsd.2 (Pi.single k 1)
      have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ ρ.mulVec (Pi.single k 1) = ρ k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval, Complex.le_def] at hk
      exact ⟨hk.1, hk.2.symm⟩
    have hdiag_le : ∀ k : ι, (ρ k k).re ≤ 1 := by
      intro k
      have htr : (ρ.trace).re = 1 := by rw [hρ.2]; simp
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at htr
      have hle : (ρ k k).re ≤ Finset.univ.sum (fun t : ι => (ρ t t).re) :=
        Finset.single_le_sum (fun t _ => (hdiag_nonneg t).1) (Finset.mem_univ k)
      linarith
    by_cases hij : i = j
    · subst hij
      have hre := hdiag_nonneg i
      have h1 : ρ i i = ((ρ i i).re : ℂ) := by
        apply Complex.ext <;> simp [hre.2]
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre.1]
      exact hdiag_le i
    · by_cases hzero : ρ i j = 0
      · rw [hzero, norm_zero]; norm_num
      · let c : ℂ := -(star (ρ i j)) / (‖ρ i j‖ : ℂ)
        let x : ι → ℂ := Pi.single (M := fun _ => ℂ) i (1 : ℂ) + Pi.single (M := fun _ => ℂ) j c
        have hx := hpsd.2 x
        have hherm : ρ j i = star (ρ i j) := by
          have := congr_fun (congr_fun hpsd.1 j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        have hval : star x ⬝ᵥ ρ.mulVec x =
            ρ i i + c * ρ i j + star c * ρ j i + star c * c * ρ j j := by
          have h1 : ∀ a : ι, (ρ.mulVec x) a = ρ a i + c * ρ a j := by
            intro a
            simp only [x, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply,
              mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          simp only [dotProduct, h1, x, Pi.star_apply, Pi.add_apply, star_add, add_mul,
            Finset.sum_add_distrib]
          have hs1 : Finset.univ.sum (fun a : ι =>
              star (Pi.single (M := fun _ => ℂ) i (1 : ℂ) a) * (ρ a i + c * ρ a j)) =
              ρ i i + c * ρ i j := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hs2 : Finset.univ.sum (fun a : ι =>
              star (Pi.single (M := fun _ => ℂ) j c a) * (ρ a i + c * ρ a j)) =
              star c * (ρ j i + c * ρ j j) := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hs1, hs2]
          ring
        rw [hval, Complex.le_def] at hx
        have hn_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr hzero
        have hn_ne : (‖ρ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn_pos)
        have hc_norm : star c * c = 1 := by
          simp only [c, Complex.star_def, map_div₀, map_neg, Complex.conj_ofReal,
            starRingEnd_self_apply]
          field_simp [hn_ne]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        have hprod1 : c * ρ i j = -((‖ρ i j‖ : ℂ)) := by
          simp only [c]
          field_simp [hn_ne]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        have hprod2 : star c * ρ j i = -((‖ρ i j‖ : ℂ)) := by
          rw [hherm]
          simp only [c, Complex.star_def, map_div₀, map_neg, Complex.conj_ofReal,
            starRingEnd_self_apply]
          field_simp [hn_ne]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        rw [hc_norm, one_mul, hprod1, hprod2] at hx
        have hre := hx.1
        simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
        linarith [hdiag_le i, hdiag_le j]
  exact hbox.of_isClosed_subset hclosed hsub

private lemma isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hempty : s = ∅
  · subst hempty; simp
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  let d : ℕ := Module.finrank ℝ E + 1
  let simplex : Set (Fin d → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ Finset.univ.sum w = 1}
  have hsimplex : IsCompact simplex := by
    let box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed simplex := by
      have heq : simplex =
          (⋂ i : Fin d, {w : Fin d → ℝ | 0 ≤ w i}) ∩
          {w : Fin d → ℝ | Finset.univ.sum w = 1} := by
        ext w; simp [simplex]
      rw [heq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hsub : simplex ⊆ box := fun w hw i _ =>
      ⟨hw.1 i, by
        have hle := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        linarith [hw.2]⟩
    exact hbox.of_isClosed_subset hclosed hsub
  let prodSet : Set ((Fin d → ℝ) × (Fin d → E)) :=
    simplex ×ˢ (Set.pi Set.univ fun _ : Fin d => s)
  have hprod : IsCompact prodSet :=
    hsimplex.prod (isCompact_univ_pi fun _ => hs)
  let f : (Fin d → ℝ) × (Fin d → E) → E := fun p => Finset.univ.sum fun i => p.1 i • p.2 i
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have himg : f '' prodSet = convexHull ℝ s := by
    ext y
    constructor
    · rintro ⟨⟨w, x⟩, ⟨hw, hx⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hx i (Set.mem_univ i)))
    · intro hy
      rw [convexHull_eq_union] at hy
      simp only [exists_prop, Set.mem_iUnion] at hy
      obtain ⟨t, ht_sub, ht_aff, hy_mem⟩ := hy
      rw [Finset.convexHull_eq] at hy_mem
      obtain ⟨w₀, hw₀_nonneg, hw₀_sum, rfl⟩ := hy_mem
      have hcard : t.card ≤ d := by
        have h := ht_aff.card_le_finrank_succ
        have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤
            Module.finrank ℝ E := Submodule.finrank_le _
        have hcard' : t.card ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 := by
          simpa using h
        omega
      let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
      let w : Fin d → ℝ := fun i =>
        if h : i.val < t.card then w₀ (e ⟨i.val, h⟩).val else 0
      let x : Fin d → E := fun i =>
        if h : i.val < t.card then (e ⟨i.val, h⟩).val else x₀
      refine ⟨(w, x), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
      · dsimp [w]; split_ifs with h
        · exact hw₀_nonneg _ (e ⟨i.val, h⟩).property
        · exact le_rfl
      · have hsum_eq : Finset.univ.sum w = Finset.univ.sum (fun j : Fin t.card => w₀ (e j).val) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin d => i.val < t.card))]
          · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; apply Fin.ext; simpa using congrArg Fin.val h
            · intro b _; refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hcard⟩, ?_, by ext; rfl⟩
              simp [b.isLt]
            · intro a ha; simp [(Finset.mem_filter.mp ha).2]
          · intro i _ hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
        rw [hsum_eq]
        have hsum2 : Finset.univ.sum (fun j : Fin t.card => w₀ (e j).val) = t.sum w₀ := by
          rw [← Finset.sum_coe_sort t w₀]
          exact Equiv.sum_comp e (fun a : t => w₀ a.val)
        rw [hsum2, hw₀_sum]
      · dsimp [x]; split_ifs with h
        · exact ht_sub (e ⟨i.val, h⟩).property
        · exact hx₀
      · dsimp [f]
        have hsum_eq : Finset.univ.sum (fun i : Fin d => w i • x i) =
            Finset.univ.sum (fun j : Fin t.card => w₀ (e j).val • (e j).val) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin d => i.val < t.card))]
          · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; apply Fin.ext; simpa using congrArg Fin.val h
            · intro b _; refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hcard⟩, ?_, by ext; rfl⟩
              simp [b.isLt]
            · intro a ha; simp [w, x, (Finset.mem_filter.mp ha).2]
          · intro i _ hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [w, hi]
        rw [hsum_eq]
        have hsum2 : Finset.univ.sum (fun j : Fin t.card => w₀ (e j).val • (e j).val) =
            t.centerMass w₀ id := by
          rw [Finset.centerMass_eq_of_sum_1 t id hw₀_sum]
          change Finset.univ.sum (fun j : Fin t.card => w₀ (e j).val • (e j).val) =
            t.sum (fun a => w₀ a • a)
          rw [← Finset.sum_coe_sort t (fun a => w₀ a • a)]
          exact Equiv.sum_comp e (fun a : t => w₀ a.val • a.val)
        exact hsum2
  rw [← himg]
  exact hprod.image hf

private lemma continuous_esymm_fin {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (ell : ℕ) (f : X → ι → ℝ) (hf : ∀ i : ι, Continuous (fun x => f x i)) :
    Continuous (fun x => (Finset.univ.val.map (f x)).esymm ell) := by
  have heq : (fun x => (Finset.univ.val.map (f x)).esymm ell) =
      (fun x => (Finset.powersetCard ell (Finset.univ : Finset ι)).sum
        (fun s => s.prod (fun i => f x i))) := by
    ext x
    exact Finset.esymm_map_val (f x) Finset.univ ell
  rw [heq]
  exact continuous_finsetSum _ fun s _ => continuous_finsetProd _ fun i _ => hf i

private lemma base_density_valid {d : ℕ} (hd : 0 < d) :
    let _ : PartialOrder ℂ := Complex.partialOrder
    let σ : Matrix (Fin d) (Fin d) ℂ := fun a c => if a = ⟨0, hd⟩ ∧ c = ⟨0, hd⟩ then 1 else 0
    σ.PosSemidef ∧ σ.trace = 1 := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let σ : Matrix (Fin d) (Fin d) ℂ := fun a c => if a = ⟨0, hd⟩ ∧ c = ⟨0, hd⟩ then 1 else 0
  change σ.PosSemidef ∧ σ.trace = 1
  refine ⟨(Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun x => ?_⟩, ?_⟩
  · ext a c
    rw [Matrix.conjTranspose_apply]
    dsimp only [σ]
    by_cases ha : a = ⟨0, hd⟩ <;> by_cases hc : c = ⟨0, hd⟩ <;> simp [ha, hc]
  · have hval : star x ⬝ᵥ σ.mulVec x = star (x ⟨0, hd⟩) * x ⟨0, hd⟩ := by
      simp only [dotProduct, Matrix.mulVec, σ, Pi.star_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · congr 1
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        have : Finset.univ.sum (fun b : Fin d => if a = ⟨0, hd⟩ ∧ b = ⟨0, hd⟩ then x b else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, Complex.star_def, mul_comm, Complex.mul_conj, Complex.le_def]
    exact ⟨Complex.normSq_nonneg _, rfl⟩
  · simp [Matrix.trace, Matrix.diag, σ]

private lemma posSemidef_sum_nonneg_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : κ → ℝ) (A : κ → Matrix ι ι ℂ)
    (hp : ∀ i, 0 ≤ p i)
    (hA : ∀ i, let _ : PartialOrder ℂ := Complex.partialOrder; (A i).PosSemidef) :
    let _ : PartialOrder ℂ := Complex.partialOrder
    (Finset.univ.sum fun i => (p i : ℂ) • A i).PosSemidef := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  dsimp only
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext r c
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := congr_fun (congr_fun (hA i).isHermitian r) c
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
    rw [hh]
  · intro x
    have hsum_dp : star x ⬝ᵥ (Finset.univ.sum fun i => (p i : ℂ) • A i).mulVec x =
        Finset.univ.sum fun i => (p i : ℂ) * (star x ⬝ᵥ (A i).mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      trans Finset.univ.sum fun r => Finset.univ.sum fun i =>
        Finset.univ.sum fun c => (p i : ℂ) * (star x r * (A i r c * x c))
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      · rw [Finset.sum_comm]
    rw [hsum_dp, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
    constructor
    · refine Finset.sum_nonneg fun i _ => ?_
      have h1 := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp (hA i)).2 x
      rw [Complex.le_def] at h1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.zero_re] at h1 ⊢
      exact mul_nonneg (hp i) h1.1
    · symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp (hA i)).2 x
      rw [Complex.le_def] at h1
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.zero_im] at h1 ⊢
      rw [← h1.2, mul_zero]

private lemma isCompact_separable (m n : ℕ) :
    let _ : PartialOrder ℂ := Complex.partialOrder
    IsCompact {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ |
      (ρ.PosSemidef ∧ ρ.trace = 1) ∧
      ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (Fin m) (Fin m) ℂ)
        (τ : Fin k → Matrix (Fin n) (Fin n) ℂ),
        (∀ i, 0 < p i) ∧ (Finset.univ.sum p = 1) ∧
        (∀ i, ((σ i).PosSemidef ∧ (σ i).trace = 1) ∧ ((τ i).PosSemidef ∧ (τ i).trace = 1)) ∧
        ρ = Finset.univ.sum fun i => (p i : ℂ) •
          ((fun (a, b) (c, d) => σ i a c * τ i b d) :
            Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)} := by
  classical
  let _ : PartialOrder ℂ := Complex.partialOrder
  dsimp only
  let prodMap : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ →
      Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    fun p (a, b) (c, d) => p.1 a c * p.2 b d
  let P : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := prodMap ''
    ({σ : Matrix (Fin m) (Fin m) ℂ | σ.PosSemidef ∧ σ.trace = 1} ×ˢ
      {τ : Matrix (Fin n) (Fin n) ℂ | τ.PosSemidef ∧ τ.trace = 1})
  have hprodMap_cont : Continuous prodMap := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    have h1 : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ =>
        p.1 r.1 c.1) := (continuous_apply c.1).comp ((continuous_apply r.1).comp continuous_fst)
    have h2 : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ =>
        p.2 r.2 c.2) := (continuous_apply c.2).comp ((continuous_apply r.2).comp continuous_snd)
    exact h1.mul h2
  have hcomp : IsCompact (convexHull ℝ P) :=
    isCompact_convexHull_of_isCompact ((isCompact_density.prod isCompact_density).image hprodMap_cont)
  suffices heq :
      {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ |
        (ρ.PosSemidef ∧ ρ.trace = 1) ∧
        ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (Fin m) (Fin m) ℂ)
          (τ : Fin k → Matrix (Fin n) (Fin n) ℂ),
          (∀ i, 0 < p i) ∧ (Finset.univ.sum p = 1) ∧
          (∀ i, ((σ i).PosSemidef ∧ (σ i).trace = 1) ∧ ((τ i).PosSemidef ∧ (τ i).trace = 1)) ∧
          ρ = Finset.univ.sum fun i => (p i : ℂ) •
            ((fun (a, b) (c, d) => σ i a c * τ i b d) :
              Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)} = convexHull ℝ P by
    rw [heq]
    exact hcomp
  ext ρ
  constructor
  · rintro ⟨_, k, p, σ, τ, hp_pos, hp_sum, hst, rfl⟩
    have hsmul : (Finset.univ.sum fun i : Fin k => (p i : ℂ) • prodMap (σ i, τ i)) =
        Finset.univ.sum fun i : Fin k => p i • prodMap (σ i, τ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ext r c; simp
    change (Finset.univ.sum fun i : Fin k => (p i : ℂ) • prodMap (σ i, τ i)) ∈ convexHull ℝ P
    rw [hsmul]
    exact (convex_convexHull ℝ P).sum_mem (fun i _ => le_of_lt (hp_pos i)) hp_sum
      (fun i _ => subset_convexHull ℝ P ⟨(σ i, τ i), ⟨(hst i).1, (hst i).2⟩, rfl⟩)
  · intro hρ
    rw [convexHull_eq_union] at hρ
    simp only [exists_prop, Set.mem_iUnion] at hρ
    obtain ⟨t, ht_sub, _, hρ_mem⟩ := hρ
    rw [Finset.convexHull_eq] at hρ_mem
    obtain ⟨w, hw_nonneg, hw_sum, rfl⟩ := hρ_mem
    let s : Finset (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := t.filter (fun x => 0 < w x)
    have hs_sum : s.sum w = 1 := by
      rw [← hw_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxs => ?_
      simp only [s, Finset.mem_filter, not_and, not_lt] at hxs
      exact le_antisymm (hxs hx) (hw_nonneg x hx)
    have hs_cm : t.centerMass w id = s.sum (fun x => w x • x) := by
      rw [Finset.centerMass_eq_of_sum_1 t id hw_sum]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxs => ?_
      simp only [s, Finset.mem_filter, not_and, not_lt] at hxs
      have hw0 : w x = 0 := le_antisymm (hxs hx) (hw_nonneg x hx)
      simp [hw0]
    rw [hs_cm]
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have hmemP : ∀ i : Fin s.card, (e i).val ∈ P :=
      fun i => ht_sub (Finset.filter_subset _ _ (e i).property)
    let σ : Fin s.card → Matrix (Fin m) (Fin m) ℂ := fun i => (hmemP i).choose.1
    let τ : Fin s.card → Matrix (Fin n) (Fin n) ℂ := fun i => (hmemP i).choose.2
    let p : Fin s.card → ℝ := fun i => w (e i).val
    have hp_pos : ∀ i, 0 < p i := fun i => (Finset.mem_filter.mp (e i).property).2
    have hp_sum : Finset.univ.sum p = 1 := by
      have : Finset.univ.sum p = s.sum w := by
        rw [← Finset.sum_coe_sort s w]
        exact Equiv.sum_comp e (fun a : s => w a.val)
      rw [this, hs_sum]
    have hst : ∀ i, ((σ i).PosSemidef ∧ (σ i).trace = 1) ∧ ((τ i).PosSemidef ∧ (τ i).trace = 1) :=
      fun i => ⟨(hmemP i).choose_spec.1.1, (hmemP i).choose_spec.1.2⟩
    have hρ_eq : s.sum (fun x => w x • x) =
        Finset.univ.sum fun i : Fin s.card => (p i : ℂ) • prodMap (σ i, τ i) := by
      rw [← Finset.sum_coe_sort s (fun x => w x • x),
        ← Equiv.sum_comp e (fun a : s => w a.val • a.val)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod_eq : prodMap (σ i, τ i) = (e i).val := (hmemP i).choose_spec.2
      rw [hprod_eq]
      ext r c; simp [p]
    have hprod_dens : ∀ i : Fin s.card,
        (prodMap (σ i, τ i)).PosSemidef ∧ (prodMap (σ i, τ i)).trace = 1 := by
      intro i
      have hkr : prodMap (σ i, τ i) = Matrix.kroneckerMap (· * ·) (σ i) (τ i) := by
        ext ⟨a, b⟩ ⟨c, d⟩; rfl
      rw [hkr]
      refine ⟨(hst i).1.1.kronecker (hst i).2.1, ?_⟩
      rw [Matrix.trace_kronecker, (hst i).1.2, (hst i).2.2, mul_one]
    have hdens : (s.sum (fun x => w x • x)).PosSemidef ∧ (s.sum (fun x => w x • x)).trace = 1 := by
      rw [hρ_eq]
      constructor
      · exact posSemidef_sum_nonneg_smul p (fun i => prodMap (σ i, τ i))
          (fun i => le_of_lt (hp_pos i)) (fun i => (hprod_dens i).1)
      · simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        have : (Finset.univ.sum fun i : Fin s.card => (p i : ℂ) * (prodMap (σ i, τ i)).trace) =
            ((Finset.univ.sum p : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hprod_dens i).2, mul_one]
        rw [this, hp_sum, Complex.ofReal_one]
    exact ⟨hdens, s.card, p, σ, τ, hp_pos, hp_sum, hst, hρ_eq⟩

private lemma exists_max_separable (m n ell : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let _ : PartialOrder ℂ := Complex.partialOrder
    let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
    ∃ x : ℝ, IsGreatest {x : ℝ | ∃ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      (ρ.PosSemidef ∧ ρ.trace = 1) ∧
      (∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (Fin m) (Fin m) ℂ)
        (τ : Fin k → Matrix (Fin n) (Fin n) ℂ),
        (∀ i, 0 < p i) ∧ (Finset.univ.sum p = 1) ∧
        (∀ i, ((σ i).PosSemidef ∧ (σ i).trace = 1) ∧ ((τ i).PosSemidef ∧ (τ i).trace = 1)) ∧
        ρ = Finset.univ.sum fun i => (p i : ℂ) •
          ((fun (a, b) (c, d) => σ i a c * τ i b d) :
            Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)) ∧
      (Finset.univ.val.map (fun i : Fin (Fintype.card (Fin m × Fin m)) =>
        Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose
          (fun (a, b) (c, d) => ρ (a, c) (b, d))).isHermitian.eigenvalues₀ i))).esymm ell = x} x := by
  classical
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  let State := Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ
  let realign : State → Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ :=
    fun ρ (i, j) (a, b) => ρ (i, a) (j, b)
  have hrealign_cont : Continuous realign :=
    continuous_pi fun p => continuous_pi fun q =>
      (continuous_apply (p.2, q.2)).comp (continuous_apply (p.1, q.1))
  let sv : State → Fin (Fintype.card (Fin m × Fin m)) → ℝ :=
    fun ρ i => Real.sqrt ((realign ρ).posSemidef_self_mul_conjTranspose.isHermitian.eigenvalues₀ i)
  have hsv_cont : ∀ i, Continuous (fun ρ : State => sv ρ i) := fun i =>
    Real.continuous_sqrt.comp ((continuous_eigenvalues₀_self_mul_conjTranspose i).comp hrealign_cont)
  let obj : State → ℝ := fun ρ => (Finset.univ.val.map (sv ρ)).esymm ell
  have hobj_cont : Continuous obj := continuous_esymm_fin ell sv hsv_cont
  let S_sep : Set State :=
    {ρ : State | (ρ.PosSemidef ∧ ρ.trace = 1) ∧
      ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (Fin m) (Fin m) ℂ)
        (τ : Fin k → Matrix (Fin n) (Fin n) ℂ),
        (∀ i, 0 < p i) ∧ (Finset.univ.sum p = 1) ∧
        (∀ i, ((σ i).PosSemidef ∧ (σ i).trace = 1) ∧ ((τ i).PosSemidef ∧ (τ i).trace = 1)) ∧
        ρ = Finset.univ.sum fun i => (p i : ℂ) •
          ((fun (a, b) (c, d) => σ i a c * τ i b d) : State)}
  have hS_sep_compact : IsCompact S_sep := isCompact_separable m n
  let σ₀ : Matrix (Fin m) (Fin m) ℂ := fun a c => if a = ⟨0, hm⟩ ∧ c = ⟨0, hm⟩ then 1 else 0
  let τ₀ : Matrix (Fin n) (Fin n) ℂ := fun b d => if b = ⟨0, hn⟩ ∧ d = ⟨0, hn⟩ then 1 else 0
  let ρ₀ : State := fun (a, b) (c, d) => σ₀ a c * τ₀ b d
  have hρ₀_dens : ρ₀.PosSemidef ∧ ρ₀.trace = 1 := by
    have hkr : ρ₀ = Matrix.kroneckerMap (· * ·) σ₀ τ₀ := by ext ⟨a, b⟩ ⟨c, d⟩; rfl
    rw [hkr]
    have hσ := base_density_valid hm
    have hτ := base_density_valid hn
    refine ⟨hσ.1.kronecker hτ.1, ?_⟩
    rw [Matrix.trace_kronecker, hσ.2, hτ.2, mul_one]
  have hne : S_sep.Nonempty := by
    refine ⟨ρ₀, hρ₀_dens, 1, fun _ => 1, fun _ => σ₀, fun _ => τ₀,
      fun _ => zero_lt_one, by simp, fun _ => ⟨base_density_valid hm, base_density_valid hn⟩, ?_⟩
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [ρ₀]
  obtain ⟨ρ_max, hρ_max_mem, hρ_max⟩ :=
    hS_sep_compact.exists_isMaxOn hne hobj_cont.continuousOn
  refine ⟨obj ρ_max, ?_, ?_⟩
  · exact ⟨ρ_max, hρ_max_mem.1, hρ_max_mem.2, rfl⟩
  · rintro x ⟨ρ, hρ1, hρ2, rfl⟩
    exact hρ_max ⟨hρ1, hρ2⟩

private lemma exists_max_traceNorm (m n ell : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let _ : PartialOrder ℂ := Complex.partialOrder
    let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
    ∃ y : ℝ, IsGreatest {x : ℝ | ∃ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      (ρ.PosSemidef ∧ ρ.trace = 1) ∧
      (Finset.univ.sum fun i : Fin (Fintype.card (Fin m × Fin m)) =>
        Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose
          (fun (a, b) (c, d) => ρ (a, c) (b, d))).isHermitian.eigenvalues₀ i)) ≤ 1 ∧
      (Finset.univ.val.map (fun i : Fin (Fintype.card (Fin m × Fin m)) =>
        Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose
          (fun (a, b) (c, d) => ρ (a, c) (b, d))).isHermitian.eigenvalues₀ i))).esymm ell = x} y := by
  classical
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  let State := Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ
  let realign : State → Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ :=
    fun ρ (i, j) (a, b) => ρ (i, a) (j, b)
  have hrealign_cont : Continuous realign :=
    continuous_pi fun p => continuous_pi fun q =>
      (continuous_apply (p.2, q.2)).comp (continuous_apply (p.1, q.1))
  let sv : State → Fin (Fintype.card (Fin m × Fin m)) → ℝ :=
    fun ρ i => Real.sqrt ((realign ρ).posSemidef_self_mul_conjTranspose.isHermitian.eigenvalues₀ i)
  have hsv_cont : ∀ i, Continuous (fun ρ : State => sv ρ i) := fun i =>
    Real.continuous_sqrt.comp ((continuous_eigenvalues₀_self_mul_conjTranspose i).comp hrealign_cont)
  let obj : State → ℝ := fun ρ => (Finset.univ.val.map (sv ρ)).esymm ell
  have hobj_cont : Continuous obj := continuous_esymm_fin ell sv hsv_cont
  let S_tn : Set State :=
    {ρ : State | (ρ.PosSemidef ∧ ρ.trace = 1) ∧ (Finset.univ.sum fun i => sv ρ i) ≤ 1}
  have hS_tn_compact : IsCompact S_tn := by
    have hclosed : IsClosed {ρ : State | (Finset.univ.sum fun i => sv ρ i) ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => hsv_cont i) continuous_const
    exact isCompact_density.of_isClosed_subset
      (isCompact_density.isClosed.inter hclosed) (fun _ h => h.1)
  let σ₀ : Matrix (Fin m) (Fin m) ℂ := fun a c => if a = ⟨0, hm⟩ ∧ c = ⟨0, hm⟩ then 1 else 0
  let τ₀ : Matrix (Fin n) (Fin n) ℂ := fun b d => if b = ⟨0, hn⟩ ∧ d = ⟨0, hn⟩ then 1 else 0
  let ρ₀ : State := fun (a, b) (c, d) => σ₀ a c * τ₀ b d
  have hρ₀_dens : ρ₀.PosSemidef ∧ ρ₀.trace = 1 := by
    have hkr : ρ₀ = Matrix.kroneckerMap (· * ·) σ₀ τ₀ := by ext ⟨a, b⟩ ⟨c, d⟩; rfl
    rw [hkr]
    have hσ := base_density_valid hm
    have hτ := base_density_valid hn
    refine ⟨hσ.1.kronecker hτ.1, ?_⟩
    rw [Matrix.trace_kronecker, hσ.2, hτ.2, mul_one]
  have hρ₀_tn : ρ₀ ∈ S_tn := by
    refine ⟨hρ₀_dens, ?_⟩
    let M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
      realign ρ₀ * (realign ρ₀).conjTranspose
    have hM_eq : M = fun p q : Fin m × Fin m =>
        if p = (⟨0, hm⟩, ⟨0, hm⟩) ∧ q = (⟨0, hm⟩, ⟨0, hm⟩) then 1 else 0 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      change Finset.univ.sum (fun x : Fin n × Fin n =>
        realign ρ₀ (a, b) x * star (realign ρ₀ (c, d) x)) =
        if (a, b) = (⟨0, hm⟩, ⟨0, hm⟩) ∧ (c, d) = (⟨0, hm⟩, ⟨0, hm⟩) then 1 else 0
      by_cases h1 : (a, b) = (⟨0, hm⟩, ⟨0, hm⟩) ∧ (c, d) = (⟨0, hm⟩, ⟨0, hm⟩)
      · rcases h1 with ⟨hp, hq⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h), Fintype.sum_prod_type]
        simp only [realign, ρ₀, σ₀, τ₀, ite_true, and_self, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1)]
        refine Finset.sum_eq_zero fun x _ => ?_
        dsimp [realign, ρ₀, σ₀, τ₀]
        by_cases ha : a = ⟨0, hm⟩ <;> by_cases hb : b = ⟨0, hm⟩ <;>
          by_cases hc : c = ⟨0, hm⟩ <;> by_cases hd : d = ⟨0, hm⟩ <;> simp_all
    have hM_idem : M * M = M := by
      ext p q
      rw [Matrix.mul_apply, hM_eq]
      dsimp only
      by_cases h : p = (⟨0, hm⟩, ⟨0, hm⟩) ∧ q = (⟨0, hm⟩, ⟨0, hm⟩)
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs <;> simp_all
    have hM_tr : (M.trace).re = 1 := by
      rw [hM_eq]
      simp [Matrix.trace, Matrix.diag]
    let hH := (realign ρ₀).posSemidef_self_mul_conjTranspose.isHermitian
    have heig_sq : ∀ i : Fin (Fintype.card (Fin m × Fin m)),
        hH.eigenvalues₀ i = 0 ∨ hH.eigenvalues₀ i = 1 := by
      intro i
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m × Fin m)))
      let v : EuclideanSpace ℂ (Fin m × Fin m) := hH.eigenvectorBasis (e i)
      have hv1 : M.mulVec v.ofLp = (hH.eigenvalues (e i) : ℂ) • v.ofLp := by
        simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis (e i)
      have hv2 : (M * M).mulVec v.ofLp =
          ((hH.eigenvalues (e i) : ℂ) * (hH.eigenvalues (e i) : ℂ)) • v.ofLp := by
        rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul]
      rw [hM_idem, hv1] at hv2
      have hne0 : v.ofLp ≠ 0 := by
        intro h0
        apply hH.eigenvectorBasis.orthonormal.ne_zero (e i)
        ext x
        exact congr_fun h0 x
      have hsc : (hH.eigenvalues (e i) : ℂ) =
          (hH.eigenvalues (e i) : ℂ) * (hH.eigenvalues (e i) : ℂ) :=
        smul_left_injective ℂ hne0 hv2
      have hscR : hH.eigenvalues (e i) = hH.eigenvalues (e i) * hH.eigenvalues (e i) := by
        exact_mod_cast hsc
      have heq_ev : hH.eigenvalues (e i) = hH.eigenvalues₀ i := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [heq_ev] at hscR
      have hfac : hH.eigenvalues₀ i * (hH.eigenvalues₀ i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hsqrt_eq : ∀ i, sv ρ₀ i = hH.eigenvalues₀ i := by
      intro i
      dsimp [sv]
      rcases heig_sq i with h0 | h1
      · rw [h0, Real.sqrt_zero]
      · rw [h1, Real.sqrt_one]
    have hsum_ev : (Finset.univ.sum fun i => hH.eigenvalues₀ i) = (M.trace).re := by
      have htr := hH.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re htr
      rw [Complex.re_sum] at hre
      have hre2 : (M.trace).re = Finset.univ.sum (fun i => hH.eigenvalues i) := by
        rw [hre]
        exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
      rw [hre2]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m × Fin m)))
      symm
      exact Equiv.sum_comp e.symm (fun i => hH.eigenvalues₀ i)
    calc
      Finset.univ.sum (fun i => sv ρ₀ i)
        = Finset.univ.sum (fun i => hH.eigenvalues₀ i) :=
          Finset.sum_congr rfl fun i _ => hsqrt_eq i
      _ = (M.trace).re := hsum_ev
      _ = 1 := hM_tr
      _ ≤ 1 := le_rfl
  obtain ⟨ρ_max, hρ_max_mem, hρ_max⟩ :=
    hS_tn_compact.exists_isMaxOn ⟨ρ₀, hρ₀_tn⟩ hobj_cont.continuousOn
  refine ⟨obj ρ_max, ?_, ?_⟩
  · exact ⟨ρ_max, hρ_max_mem.1, hρ_max_mem.2, rfl⟩
  · rintro x ⟨ρ, hρ1, hρ2, rfl⟩
    exact hρ_max ⟨hρ1, hρ2⟩

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  refine ⟨fun m n ell => if h : 0 < m ∧ 0 < n then
      (exists_max_separable m n ell h.1 h.2).choose else 0,
    fun m n ell => if h : 0 < m ∧ 0 < n then
      (exists_max_traceNorm m n ell h.1 h.2).choose else 0, ?_⟩
  intro m n ell hm hmn _ _
  have h : 0 < m ∧ 0 < n := ⟨by omega, by omega⟩
  simp only [h, and_self, dite_true]
  exact ⟨(exists_max_separable m n ell h.1 h.2).choose_spec,
    (exists_max_traceNorm m n ell h.1 h.2).choose_spec⟩
