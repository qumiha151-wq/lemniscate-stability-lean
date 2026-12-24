import Migration.Carrier.MovingSolver.ExactRightInverse

/-! # A contraction onto real solutions by one Hermitian frequency projection -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingSolver

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}

def sym (U : ℝ → ℝ → ℂ) (ξ q : ℝ) :=
  (2:ℂ)⁻¹*(U ξ q+conj (U (-ξ) q))

theorem kernel_reflection (t ξ : ℝ) : kernel t (-ξ) = conj (kernel t ξ) := by
  rw [kernel,kernel,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp

theorem reflect_integral (f : ℝ → ℂ) (t : ℝ) :
    TimeFourier.inverse (fun ξ => conj (f (-ξ))) t = conj (TimeFourier.inverse f t) := by
  unfold TimeFourier.inverse
  rw [map_mul,map_inv₀,Complex.conj_ofReal,←integral_conj]
  rw [←integral_neg_eq_self (fun ξ => kernel (-t) ξ * conj (f (-ξ))) volume]
  simp only [neg_neg,kernel_reflection,map_mul]

theorem sym_value (h : Integrable (fun ξ => U ξ q)) (t : ℝ) :
    invert (sym U) t q=(↑(invert U t q).re:ℂ) := by
  have j : Integrable (fun ξ => conj (U (-ξ) q)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h.comp_neg
  unfold invert sym
  rw [inverse_scale,inverse_add h j,reflect_integral (fun ξ => U ξ q),Complex.add_conj]
  push_cast
  ring

theorem sym_parity (h : ∀ ξ, Parity σ (U ξ)) (s : conj σ=σ) (ξ : ℝ) :
    Parity σ (sym U ξ) := by
  constructor
  · intro q; simp only [sym,(h _).per q]
  intro q
  simp only [sym,(h _).flip q,map_mul,s]
  ring

theorem sym_bound (h : ∀ ξ q, ‖U ξ q‖ ≤ A) (ξ q : ℝ) : ‖sym U ξ q‖≤A := by
  rw [sym,norm_mul,norm_inv,Complex.norm_ofNat,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_conj,two_mul]
  exact add_le_add (h _ _) (h _ _)

end

/-! ## A real linear contractive projection on the eleven normalized outputs -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}
variable {i₀ : SpectralData.Part} {U₀ V₀ : Signal σ}

theorem sym_cont (h : Continuous (Function.uncurry U)) : Continuous (Function.uncurry (sym U)) :=
  (h.add (Complex.conjCLE.continuous.comp
    (h.comp (continuous_fst.neg.prodMk continuous_snd)))).const_mul _

def project (s : conj σ=σ) (u : Signal σ) : Signal σ :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Function.uncurry (sym (sample u)))
    (sym_cont (sample_cont u)) ‖u‖ (fun p => sym_bound (sample_le u) p.1 p.2),
    sym_parity (sample_parity u) s⟩

theorem project_norm (s : conj σ=σ) (u : Signal σ) : ‖project s u‖ ≤ ‖u‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr
    (fun p => sym_bound (sample_le u) p.1 p.2)

theorem project_read (s : conj σ=σ) (u : Signal σ) (ξ q : ℝ) :
    sample (project s u) ξ q = sym (sample u) ξ q := rfl

theorem project_linear (s : conj σ=σ) (a : ℝ) (u v : Signal σ) :
    project s (a • u+v) = a • project s u+project s v := by
  have e (y : Signal σ) (ξ q : ℝ) : sample (a • y) ξ q = (a:ℂ)*sample y ξ q :=
    Complex.real_smul
  apply sample_ext
  intro ξ q
  simp only [sample_add,e,project_read,sym,map_add,map_mul,Complex.conj_ofReal]
  ring

theorem sign_real (i : SpectralData.Part) : conj i.sign = i.sign := by
  cases i <;> simp [SpectralData.Part.sign]

def projectAll (x : Solution) : Solution := fun i => project (sign_real i) (x i)

theorem projectAll_norm (x : Solution) : ‖projectAll x‖≤‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    (project_norm (sign_real i) (x i)).trans (norm_le_pi_norm x i)

def realProjection : Solution →L[ℝ] Solution :=
  let m : Solution →ₗ[ℝ] Solution := {
    toFun := projectAll
    map_add' := fun x y => by
      funext i
      have j := project_linear (sign_real i) 1 (x i) (y i)
      rw [one_smul,one_smul] at j
      exact j
    map_smul' := fun a x => by
      have z : projectAll 0=0 := norm_le_zero_iff.mp (by simpa using projectAll_norm 0)
      have h (x y : Solution) : projectAll (a • x+y) = a • projectAll x+projectAll y :=
        funext fun i => project_linear (sign_real i) a (x i) (y i)
      simpa only [z,add_zero,RingHom.id_apply] using h x 0 }
  m.mkContinuous 1 (fun x => by rw [one_mul]; exact projectAll_norm x)

theorem projection_norm : ‖realProjection‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => (one_mul ‖x‖).symm ▸ projectAll_norm x)

end

/-! ## Conjugate reflection is precisely the projection onto real-valued outputs -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}
variable {i₀ : SpectralData.Part} {U₀ V₀ : Signal σ}

theorem size_even (k : ℕ) (N : ℝ) (i : SpectralData.Part) (ξ : ℝ) :
    SpectralData.Part.size k N i (-ξ) = SpectralData.Part.size k N i ξ := by
  cases i <;> try (rename_i e; cases e)
  all_goals simp [SpectralData.Part.size,negative,TimeAlgebra.weight,μ,envelope,TimeFourier.scale]

theorem spectral_project (k : ℕ) (N : ℝ) (x : Solution) (i : SpectralData.Part) :
    spectral k N (realProjection x) i = sym (spectral k N x i) := by
  change readout _ (project (sign_real i) (x i)) = _
  funext ξ q
  simp only [spectral,readout,project_read,sym,size_even,map_mul,Complex.conj_ofReal]
  ring

theorem real_read (n : 2≤N) (a : 2≤k) (x : Solution) (i : SpectralData.Part) (t q : ℝ) :
    SpectralData.value k N (realProjection x) i t q =
      ↑(SpectralData.value k N x i t q).re := by
  have h := (profile_trace (output_profile k N x i) (part_int n a i)).int q
  rw [SpectralData.value,spectral_project]
  exact sym_value h t

theorem project_twice (x : Solution) : realProjection (realProjection x)=realProjection x := by
  apply spectral_inj 2 2
  funext i ξ q
  rw [spectral_project,spectral_project]
  simp only [sym,neg_neg,map_add,map_mul,map_inv₀,map_ofNat,starRingEnd_self_apply]
  ring

end

/-! ## Real part commutes with the spatial jet including the divided trace -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}
variable {i₀ : SpectralData.Part} {U₀ V₀ : Signal σ}

def proj : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
theorem proj_eq (z : ℂ) : proj z=↑z.re := rfl

theorem proj_apply (z : ℂ) : proj z=(2:ℂ)⁻¹*(z+conj z) := by
  rw [proj_eq,Complex.add_conj]
  push_cast
  ring

theorem proj_mul (h : conj a=a) (w : ℂ) : proj (a*w)=a*proj w := by
  rw [proj_apply,proj_apply,map_mul,h]
  ring

theorem proj_left (r : ℝ) (w : ℂ) : proj (r*w)=↑r*proj w :=
  proj_mul (Complex.conj_ofReal r) w

theorem d_proj (h : HasDerivAt f a q) : HasDerivAt (fun t => proj (f t)) (proj a) q :=
  proj.hasFDerivAt.comp_hasDerivAt q h

theorem proj_state (s : State) : Jet (fun j q => proj (s.val j q)) := by
  refine ⟨fun i => proj.continuous.comp (s.val i).continuous,?_,?_,
    fun q => d_proj (dy s q),fun q => d_proj (dz s q),
    fun q => d_proj (db s q),fun q => d_proj (di s q)⟩
  · intro i
    have u := symmetry_state s i
    have e : conj i.sign=i.sign := by cases i <;> simp [Slot.sign]
    exact ⟨fun q => congrArg proj (u.per q),fun q => by rw [u.flip,proj_mul e]⟩
  intro q
  rw [state_trace s q,map_add,si,proj_left]

def realState (s : State) : State := (proj_state s).realize.choose

theorem real_slot (s : State) (i : Slot) (q : ℝ) :
    (realState s).val i q=proj (s.val i q) :=
  congrFun ((proj_state s).realize.choose_spec i) q

theorem real_records (n : 2≤N) (a : 2≤k) (h : Records k N d x s) :
    Records k N d (realProjection x) (realState ∘ s) := by
  have v (j : SpectralData.Part) (t q : ℝ) :
      SpectralData.value k N (realProjection x) j t q = proj (SpectralData.value k N x j t q) :=
    real_read n a x j t q
  constructor <;> intro t q <;> simp only [v,Function.comp_apply,real_slot]
  · rw [h.height]
  · rw [h.slope]
  · rw [h.density,proj_left]
  · rw [h.turn]
  · rw [h.scaled,proj_left]
  · have i := congrArg proj (h.second t q)
    simpa only [map_add,proj_mul (show conj (R (d t) q:ℂ)⁻¹=(R (d t) q:ℂ)⁻¹ by simp)] using i
  · simpa only [map_add,proj_left] using congrArg proj (h.current t q)
  simpa only [map_add,proj_left,proj_mul (show conj ((R (d t) q:ℂ)^2)=(R (d t) q:ℂ)^2 by simp)]
    using congrArg proj (h.quotient t q)

end

/-! ## Reality is compatible with the three rows and their time derivatives -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}
variable {i₀ : SpectralData.Part} {U₀ V₀ : Signal σ}

theorem real_mass (δ : ℝ) (s : State) (q : ℝ) :
    bare δ (realState s) q=proj (bare δ s q) := by
  have e : conj (wm δ q)=wm δ q := by simp only [wm,si,map_add,map_mul,map_sub,map_pow,map_one,Complex.conj_ofReal]
  simp only [bare,real_slot,map_add,proj_mul e,proj_mul (a:=2) (by simp only [map_ofNat]),proj_left,co]

theorem real_first (δ : ℝ) (s : State) (q : ℝ) :
    fixedRow δ .G q (realState s)=proj (fixedRow δ .G q s) := by
  have e : conj (2*(δ:ℂ))=2*(δ:ℂ) := by simp only [map_mul,map_ofNat,Complex.conj_ofReal]
  simp only [fixed_g,real_slot,map_add,map_sub,proj_mul e]

def realField (U : ℝ → ℝ → ℂ) (t q : ℝ) := proj (U t q)

theorem real_equation (v : Equation d s G₁ J₁ P₁) :
    Equation d (realState ∘ s) (realField G₁) (realField J₁) (realField P₁) := by
  have h : conj (1/2:ℂ)=1/2 := by simp only [map_div₀,map_one,map_ofNat]
  constructor
  · intro t q
    have i := d_proj (v.first t q)
    simp only [map_sub,proj_mul h] at i
    simp only [Function.comp_apply,real_slot,real_first,realField]
    exact i
  · intro t q
    have e : conj (wm (d t) q)=wm (d t) q := by simp only [wm,si,map_add,map_mul,map_sub,map_pow,map_one,Complex.conj_ofReal]
    simp only [Function.comp_apply,real_slot,realField]
    simpa only [proj_mul e,map_add,proj_mul (a:=2) (by simp only [map_ofNat]),co,proj_left]
      using congrArg proj (v.middle t q)
  intro t q
  have z := d_proj (v.last t q)
  simp only [map_sub,proj_mul h,map_add] at z
  simp only [Function.comp_apply,real_slot,real_mass,realField]
  exact z

def RealOutput (x : Solution) (s : ℝ → State) : Prop :=
  realProjection x=x ∧ ∀ t i q, conj ((s t).val i q)=(s t).val i q

def RealSolves (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (u : Source) (x : Solution) : Prop :=
  ∃ s : ℝ → State, RealOutput x s ∧ Records k N d x s ∧ Equation d s
    (realField (force (envelope k N) d u .G)) (realField (force (envelope k N) d u .J))
    (realField (force (envelope k N) d u .P))

theorem project_solution (n : 2≤N) (a : 2≤k) (h : Solves k N d u x) :
    RealSolves k N d u (realProjection x) := by
  obtain ⟨s,v,e⟩ := h
  exact ⟨realState ∘ s,⟨project_twice _,fun t i q => by
    simp only [Function.comp_apply,real_slot,proj_eq,Complex.conj_ofReal]⟩,
    real_records n a v,real_equation e⟩

end

/-! ## Uniform real right inverse for real data by one final projection -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
open LowHeight LowMass
variable {j : SpectralData.Part}
variable {x y₀ : Solution} {s r : ℝ → State}
variable {G₁ J₁ P₁ G₂ J₂ P₂ : ℝ → ℝ → ℂ}
variable {T₁ T₂ : Source →L[ℂ] Solution} {E₁ E₂ : Source →L[ℂ] Source}
variable {i₀ : SpectralData.Part} {U₀ V₀ : Signal σ}

def RealInverse (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (T : Source →L[ℝ] Solution) : Prop :=
  ∀ u, RealSolves k N d u (T u)

theorem real_solution (h : RealSolves k N d u x)
    (e : ∀ i t q, conj (force (envelope k N) d u i t q)=force (envelope k N) d u i t q) :
    ∃ s : ℝ → State, RealOutput x s ∧ Records k N d x s ∧ Equation d s
      (force (envelope k N) d u .G) (force (envelope k N) d u .J) (force (envelope k N) d u .P) := by
  have m (i : Row) : realField (force (envelope k N) d u i)=force (envelope k N) d u i :=
    funext fun t => funext fun q => Complex.conj_eq_iff_re.mp (e i t q)
  obtain ⟨s,r,v,g⟩ := h
  rw [m,m,m] at g
  exact ⟨s,r,v,g⟩

theorem moving_real_inverse (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
      ∃ T : Source →L[ℝ] Solution, ‖T‖≤C*Correction.loss j N ∧ RealInverse k N d T := by
  obtain ⟨C,h,j,e⟩ := moving_right_inverse p c a r
  refine ⟨C,h,j,?_⟩
  filter_upwards [e,eventually_ge_atTop 2] with N f n
  intro d l v
  obtain ⟨T,t,i⟩ := f v
  refine ⟨realProjection.comp (T.restrictScalars ℝ),?_,fun u => project_solution n a (i u)⟩
  exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg T).trans t) fun u =>
    (projectAll_norm (T u)).trans (T.le_of_opNorm_le t u)

theorem real_values (n : 2≤N) (a : 2≤k) (h : realProjection x=x)
    (i : SpectralData.Part) (t q : ℝ) :
    conj (SpectralData.value k N x i t q) = SpectralData.value k N x i t q := by
  have y := real_read n a x i t q
  rw [h] at y
  exact Complex.conj_eq_iff_re.mpr y.symm

end

end MovingSolver

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingSolver.reflect_integral
#print axioms MigrationGeometry.Carrier.MovingSolver.sym_value
#print axioms MigrationGeometry.Carrier.MovingSolver.sym_parity
#print axioms MigrationGeometry.Carrier.MovingSolver.sym_bound
#print axioms MigrationGeometry.Carrier.MovingSolver.project_norm
#print axioms MigrationGeometry.Carrier.MovingSolver.project_linear
#print axioms MigrationGeometry.Carrier.MovingSolver.projection_norm
#print axioms MigrationGeometry.Carrier.MovingSolver.size_even
#print axioms MigrationGeometry.Carrier.MovingSolver.spectral_project
#print axioms MigrationGeometry.Carrier.MovingSolver.real_read
#print axioms MigrationGeometry.Carrier.MovingSolver.project_twice
#print axioms MigrationGeometry.Carrier.MovingSolver.d_proj
#print axioms MigrationGeometry.Carrier.MovingSolver.proj_state
#print axioms MigrationGeometry.Carrier.MovingSolver.real_records
#print axioms MigrationGeometry.Carrier.MovingSolver.real_equation
#print axioms MigrationGeometry.Carrier.MovingSolver.project_solution
#print axioms MigrationGeometry.Carrier.MovingSolver.real_solution
#print axioms MigrationGeometry.Carrier.MovingSolver.moving_real_inverse
#print axioms MigrationGeometry.Carrier.MovingSolver.real_values
