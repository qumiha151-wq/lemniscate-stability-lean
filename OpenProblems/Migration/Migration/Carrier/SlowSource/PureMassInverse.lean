import Migration.Carrier.SlowSource.ShiftedMass

/-! # Exact slow mass inversion using the derivative without an inverse-width loss -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowSource

section
open LowHeight LowMass MovingSolver
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

def liftSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :
    SpectralData.Part → ℝ → ℝ → ℂ
  | .density => density k N d l u
  | .scaled => scaled k N d l u
  | .turn => shift k N u
  | .current false => stream k N u
  | _ => fun _ _ => 0

include b in
theorem pack_lift (u : Source) :
    ∃ x : Solution, ‖x‖ ≤ totalCost J k B c N*‖u‖ ∧
      spectral k N x=liftSpec k N d l u := by
  obtain ⟨p,x,h,v,f,_⟩ := total_price b
  have z (i : SpectralData.Part) := Profile.zero (mul_nonneg p (norm_nonneg u))
    (fun η => ((SpectralData.Part.env k N i).pos η).le) i.sign
  apply pack_solution
  intro i
  cases i with
  | height => exact z .height
  | slope => exact z .slope
  | density => exact ((broaden b.one (density_data b).1).mono (base_env _ _) f).profile u
  | scaled => exact ((broaden b.one (scaled_data b).1).mono (base_env _ _) v).profile u
  | turn =>
    have y := (shift_bound b.one k).widen (fun η => (slow_chain b.one k η).2)
    exact ((broad_one b.one y).mono (weighted_env _ _ _) x).profile u
  | current i =>
    cases i
    · exact ((stream_bound k N).mono (base_env _ _) h).profile u
    exact z (.current true)
  | second i => exact z (.second i)
  | quotient i => exact z (.quotient i)

theorem lift_records (b : Setting k J N B c d l) (e : spectral k N x₀=liftSpec k N d l u) :
    Records k N d x₀ (freeState b u) := by
  have y (t q : ℝ) : invert (density k N d l u) t q=(R (d t) q:ℂ)*freeB k N u t :=
    (density_data b).2 _ t q
  have j := (scaled_data b).2 u
  have z (i : SpectralData.Part) (t q : ℝ) :
      SpectralData.value k N x₀ i t q=invert (liftSpec k N d l u i) t q := by
    rw [SpectralData.value,e]; rfl
  have a (t q : ℝ) : invert (fun _ _ => 0) t q=0 := inverse_zero t
  constructor <;> intro t q <;>
    simp only [z,liftSpec,a,free_read,freeFields,y,j,mul_zero,add_zero] <;> rfl

end

/-! ## Pack the compensating current and mass in the two unweighted source coordinates -/

section
open LowHeight LowMass MovingSolver
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

def pair (U V : ℝ → ℝ → ℂ) : Port → ℝ → ℝ → ℂ
  | .j₀ => U
  | .p => V
  | _ => fun _ _ => 0

theorem pair_source (p : 0≤K) (h : Profile (-1) (envelope k N) K U)
    (v : Profile 1 (envelope k N) K V) :
    ∃ x : Source, ‖x‖≤K ∧ raw (envelope k N) x=pair U V := by
  apply pack_source (base_env k N)
  intro i
  cases i
  · exact Profile.zero p (fun η => (envelope_pos _ _ _).le) _
  · exact Profile.zero p (fun η => mul_nonneg (envelope_pos _ _ _).le (μ_pos _).le) _
  · exact h
  · exact Profile.zero p (fun η => mul_nonneg (envelope_pos _ _ _).le (μ_pos _).le) _
  exact v

theorem pair_rows (d : ℝ → ℝ) (e : raw (envelope k N) v=pair U V) (t q : ℝ) :
    force (envelope k N) d v .G t q=0 ∧ force (envelope k N) d v .J t q=invert U t q ∧
    force (envelope k N) d v .P t q=(R (d t) q:ℂ)*invert V t q := by
  simp only [force,assemble,physical,e,pair,inverse_zero,mul_zero,add_zero,invert,and_self]

include b in
theorem pack_compensation (u : Source) :
    ∃ v : Source, ‖v‖ ≤ totalCost J k B c N*‖u‖ ∧
      raw (envelope k N) v=pair (stream k N u) (compensation k N d l u) := by
  obtain ⟨p,_,h,_,_,j⟩ := total_price b
  exact pair_source (mul_nonneg p (norm_nonneg u))
    (((stream_bound k N).mono (base_env _ _) h).profile u)
    (((broaden b.one (compensation_data b).1).mono (base_env _ _) j).profile u)

def PureMass (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (U : ℝ → ℝ → ℂ) (x : Solution) : Prop :=
  ∃ s : ℝ → State, Records k N d x s ∧ Equation d s (fun _ _ => 0) (fun _ _ => 0) U

theorem completed (b : Setting k J N B c d l) (e : spectral k N x₀=liftSpec k N d l u)
    (h : raw (envelope k N) v=pair (stream k N u) (compensation k N d l u))
    (r : Solves k N d v y₀) :
    PureMass k N d (invert (mass k N u)) (x₀+y₀) := by
  obtain ⟨s,i,j⟩ := r
  refine ⟨freeState b u+s,record_add b.n b.a (lift_records b e) i,?_⟩
  have a := equation_add (free_equation b u) j
  convert a using 1
  all_goals
    funext t q
    obtain ⟨v₀,v₁,v₂⟩ := pair_rows d h t q
    simp only [Pi.add_apply,v₀,v₁,v₂,freeI,(compensation_data b).2]
    ring

end

/-! ## A uniform pure mass bound in terms of the shifted derivative alone -/

section
open LowHeight LowMass MovingSolver
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

theorem pure_bound (b : Setting k J N B c d l) {T : Source →L[ℂ] Solution}
    (i : RightInverse k N d T) (h : ‖T‖≤A) (u : Source) :
    ∃ x : Solution, ‖x‖≤(1+A)*totalCost J k B c N*‖u‖ ∧
      PureMass k N d (invert (mass k N u)) x := by
  obtain ⟨x,p,e⟩ := pack_lift b u
  obtain ⟨v,w,g⟩ := pack_compensation b u
  refine ⟨x+T v,?_,completed b e g (i v)⟩
  have a := (norm_nonneg T).trans h
  exact (norm_add_le _ _).trans ((add_le_add p
    ((T.le_of_opNorm_le h v).trans (mul_le_mul_of_nonneg_left w a))).trans_eq (by ring))

def shifted (U : ℝ → ℝ → ℂ) (η q : ℝ) := frequency η*U η q

theorem rate_lift (p : 0≤K) (h : Profile 1 (envelope k N) K (shifted U)) :
    ∃ u : Source, ‖u‖≤K ∧ mass k N u=U := by
  obtain ⟨u,i,e⟩ := pair_source p
    (Profile.zero p (fun η => (envelope_pos k N η).le) (-1)) h
  refine ⟨u,i,?_⟩
  funext η q
  rw [mass,rate,e,pair,shifted,mul_div_cancel_left₀ _ (freq_ne η)]

def RealMass (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x : Solution) : Prop :=
  ∃ s : ℝ → State, RealOutput x s ∧ Records k N d x s ∧
    Equation d s (fun _ _ => 0) (fun _ _ => 0) (fun t q => ↑(F t q))

theorem project_mass (n : 2≤N) (a : 2≤k) (g : ∀ t q, invert U t q=↑(F t q))
    (h : PureMass k N d (invert U) x₀) : RealMass k N d F (realProjection x₀) := by
  obtain ⟨r,i,v⟩ := h
  refine ⟨realState ∘ r,⟨project_twice _,fun t j q => by
    simp only [Function.comp_apply,real_slot,proj_eq,Complex.conj_ofReal]⟩,real_records n a i,?_⟩
  have y := real_equation v
  unfold realField at y
  simpa only [g,proj_eq,Complex.zero_re,Complex.ofReal_zero,Complex.ofReal_re] using y

theorem pure_inverse (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
      ∀ {K : ℝ} {F : ℝ → ℝ → ℝ} {U : ℝ → ℝ → ℂ},
      0≤K → Profile 1 (envelope k N) K (shifted U) → (∀ t q, invert U t q=↑(F t q)) →
      ∃ x : Solution, ‖x‖≤C*Correction.loss j N*K ∧ RealMass k N d F x := by
  obtain ⟨A,v,j,h⟩ := moving_right_inverse p c a r
  obtain ⟨C,y,i,z⟩ :=
    ((LogBound.const zero_le_one).add (log_price v j)).mul (total_log p J k c)
  refine ⟨C,y,i,?_⟩
  filter_upwards [z,h,eventually_ge_atTop 2,eventually_thin] with N m e n t
  intro d l w K F U b g x
  obtain ⟨T,j₀,u⟩ := e w
  obtain ⟨s,s₀,s₁⟩ := rate_lift b g
  obtain ⟨o,w₀,w₁⟩ := pure_bound ⟨n,a,r,t,w⟩ u j₀ s
  rw [s₁] at w₁
  refine ⟨realProjection o,(projectAll_norm o).trans (w₀.trans ?_),project_mass n a x w₁⟩
  exact mul_le_mul m.2 s₀ (norm_nonneg _) (m.1.trans m.2)

end

end SlowSource

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowSource.pack_lift
#print axioms MigrationGeometry.Carrier.SlowSource.lift_records
#print axioms MigrationGeometry.Carrier.SlowSource.pair_source
#print axioms MigrationGeometry.Carrier.SlowSource.pack_compensation
#print axioms MigrationGeometry.Carrier.SlowSource.completed
#print axioms MigrationGeometry.Carrier.SlowSource.pure_bound
#print axioms MigrationGeometry.Carrier.SlowSource.rate_lift
#print axioms MigrationGeometry.Carrier.SlowSource.project_mass
#print axioms MigrationGeometry.Carrier.SlowSource.pure_inverse
