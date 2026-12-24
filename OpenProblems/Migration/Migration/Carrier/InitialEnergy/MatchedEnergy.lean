import Migration.Carrier.WeightedOval.FreeMigration

/-! # Matching the two derivatives of the actual initial curves -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace InitialEnergy

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}

/-- Position in the original microscopic units, at a fixed slow time. -/
def profile (f : ℝ → ℂ) (u x : ℝ) :=
  ((u*drift:ℝ):ℂ) * f (x/u) + P x * deriv f (x/u)

theorem slow (d : Differentiable ℝ f) (u x : ℝ) :
    HasDerivAt (fun y => f (y/u)) (((u⁻¹:ℝ):ℂ)*deriv f (x/u)) x := by
  apply ((d _).hasDerivAt.scomp x ((hasDerivAt_id' x).div_const u)).congr_deriv
  rw [Complex.real_smul,one_div]

theorem first (d : ContDiff ℝ ∞ f) (p : 0<u) (x : ℝ) :
    deriv (profile f u) x = deriv f (x/u)*T x +
      (↑(u⁻¹:ℝ):ℂ)*P x*deriv (deriv f) (x/u) := by
  have b := contDiff_infty_iff_deriv.mp d
  have k := ((slow b.1 u x).const_mul ((u*drift:ℝ):ℂ)).add
    ((P_d x).mul (slow (b.2.differentiable (by simp)) u x))
  apply HasDerivAt.deriv
  apply k.congr_deriv
  rw [Complex.ofReal_mul,Complex.ofReal_inv]
  have i : (u:ℂ)≠0 := by exact_mod_cast p.ne'
  field_simp
  ring

theorem second (d : ContDiff ℝ ∞ f) (p : 0<u) (x : ℝ) :
    deriv (deriv (profile f u)) x = deriv f (x/u)*((k x:ℂ)*N x) +
      (↑(u⁻¹:ℝ):ℂ)*((2*T x-(drift:ℂ))*deriv (deriv f) (x/u) +
        (↑(u⁻¹:ℝ):ℂ)*P x*deriv (deriv (deriv f)) (x/u)) := by
  have b := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp d).2
  have m := ((slow b.1 u x).mul (T_d x)).add
    (((P_d x).const_mul (↑(u⁻¹:ℝ):ℂ)).mul (slow (b.2.differentiable (by simp)) u x))
  rw [funext (first d p)]
  apply HasDerivAt.deriv
  apply m.congr_deriv
  ring

theorem regular (d : ContDiff ℝ ∞ f) (u : ℝ) : ContDiff ℝ ∞ (profile f u) := by
  have b := (contDiff_infty_iff_deriv.mp d).2
  have j := P_smooth
  unfold profile
  fun_prop

end

/-! ## A uniform error bound on the slow period -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}

theorem simultaneous (d : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, 0≤K ∧ (∀ x, ‖P x‖≤K) ∧ (∀ x, ‖2*T x-(drift:ℂ)‖≤K) ∧
      ∀ s∈cell, ‖deriv (deriv f) s‖≤K ∧ ‖deriv (deriv (deriv f)) s‖≤K := by
  have b := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp d).2).2
  have c := (contDiff_infty_iff_deriv.mp b).2
  have l : IsCompact cell := isCompact_Icc
  obtain ⟨p,h⟩ := l.exists_bound_of_continuousOn P_smooth.continuous.continuousOn
  obtain ⟨v,i⟩ := l.exists_bound_of_continuousOn b.continuous.continuousOn
  obtain ⟨w,j⟩ := l.exists_bound_of_continuousOn c.continuous.continuousOn
  refine ⟨max (max 0 p) (max (2+drift) (max v w)),le_max_of_le_left (le_max_left ..),
    fun x => ?_,fun x => ?_,fun s g => ?_⟩
  · obtain ⟨y,r,e⟩ := P_period.exists_mem_Ico period_pos x 0
    rw [zero_add] at r
    rw [e]
    exact le_max_of_le_left (le_max_of_le_right (h y (Ico_subset_Icc_self r)))
  · apply le_max_of_le_right
    apply le_max_of_le_left
    simpa only [norm_mul,T_norm,Complex.norm_real,Real.norm_of_nonneg drift_pos.le,
      mul_one,Complex.norm_two] using norm_sub_le (2*T x) (drift:ℂ)
  exact ⟨le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (i s g))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (j s g)))⟩

def Accuracy (f g : ℝ → ℂ) (u K : ℝ) :=
  ∀ s∈cell, ‖deriv g (u*s)-deriv f s*T (u*s)‖≤K ∧
    ‖deriv (deriv g) (u*s)-deriv f s*((k (u*s):ℂ)*N (u*s))‖≤K

theorem accuracy (d : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, 0≤K ∧ ∀ u : ℝ, 1≤u → Accuracy f (profile f u) u (K*u⁻¹) := by
  obtain ⟨M,p,i,j,b⟩ := simultaneous d
  refine ⟨2*M^2,by positivity,fun u h s v => ?_⟩
  have m := zero_lt_one.trans_le h
  have a := inv_le_one_of_one_le₀ h
  obtain ⟨l,r⟩ := b s v
  rw [first d m,second d m,mul_div_cancel_left₀ _ m.ne',
    add_sub_cancel_left,add_sub_cancel_left]
  have t : ‖(↑(u⁻¹:ℝ):ℂ)‖ = u⁻¹ := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  constructor
  · rw [norm_mul,norm_mul,t]
    calc
      _ ≤ u⁻¹*M*M := by gcongr; exact i _
      _ ≤ _ := by linarith only [show 0≤u⁻¹*M^2 by positivity]
  rw [norm_mul,t,mul_comm (2*M^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_mul,t]
  calc
    _ ≤ M*M+1*M*M := by
      gcongr
      · exact j _
      · exact i _
    _ = _ := by ring

end

/-! ## Extracting the curvature error from the retained first derivative -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Comparison Macroscopic
variable {h v : ℝ → ℂ} {R ε : ℝ}

theorem combination {a b c d : ℂ} (i : ‖a-(b+c)‖≤R) (p : ‖b-d‖≤K) (l : ‖c‖≤ε) :
    ‖a-d‖≤R+K+ε := by
  rw [show a-d=(a-(b+c)+(b-d))+c by abel]
  exact (norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add i p)) l)

theorem slope_formula (d : ContDiff ℝ 2 g) (q : ContDiff ℝ 2 h) (w : ContDiff ℝ 2 v) :
    deriv (g-(h+v))=deriv g-(deriv h+deriv v) := by
  funext x
  rw [deriv_sub (g:=h+v) (d.differentiable (by decide) x) ((q.add w).differentiable (by decide) x),
    deriv_add (q.differentiable (by decide) x) (w.differentiable (by decide) x)]
  rfl

theorem bend_formula (d : ContDiff ℝ 2 g) (q : ContDiff ℝ 2 h) (w : ContDiff ℝ 2 v) (x : ℝ) :
    deriv (deriv (g-(h+v))) x=deriv (deriv g) x-(deriv (deriv h) x+deriv (deriv v) x) := by
  have a : ContDiff ℝ 1 (deriv g) := d.deriv'
  have b : ContDiff ℝ 1 (deriv h) := q.deriv'
  have c : ContDiff ℝ 1 (deriv v) := w.deriv'
  rw [slope_formula d q w,deriv_sub (g:=deriv h+deriv v) (a.differentiable (by decide) x) ((b.add c).differentiable (by decide) x),
    deriv_add (b.differentiable (by decide) x) (c.differentiable (by decide) x)]

theorem Accuracy.transfer (r : Accuracy f h u K) (d : ContDiff ℝ 2 g) (q : ContDiff ℝ 2 h)
    (w : ContDiff ℝ 2 v) (i : Static n (j+1) (deriv (g-(h+v))) R)
    (l : ∀ x, ‖deriv v x‖≤ε) (k : ∀ x, ‖deriv (deriv v) x‖≤ε) :
    Accuracy f g u (R+K+ε) := by
  intro s z
  have y := static_position i.derivative (u*s)
  rw [bend_formula d q w] at y
  have a := static_position i (u*s)
  rw [slope_formula d q w,Pi.sub_apply,Pi.add_apply] at a
  exact ⟨combination a (r _ z).1 (l _),combination y (r _ z).2 (k _)⟩

end

/-! ## The same slices as in the free migration construction -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Comparison Macroscopic
variable {h v : ℝ → ℂ} {R ε : ℝ}
open Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A r F G : ℝ} {X₀ X U : Comparison.Sequence}
  {D : Branch} {W : Background Y A 0}

theorem frozen_profile (Y : ℝ → ℝ → ℂ) (p : 0<n) (ht : t∈Ioo A 0) :
    pose Y n (t / TwoModes.rate n) = profile (Y t) n := by
  funext x
  simp only [pose,Orbit.center,scaleAt,da,profile,(observation p ht).2,Int.cast_natCast]

variable (hX : Linked D W r (j+1) X₀ X U F G) (ht : t∈Ioo A 0)
include hX ht

theorem traces : ∀ᶠ n : ℕ in atTop,
    let g := atTime (positivePart X) t n
    let v := atTime (train D Y r) t n
    ContDiff ℝ 2 g ∧ ContDiff ℝ 2 v ∧
    Static n (j+1) (deriv (g-(profile (Y t) n+v))) (G*(n:ℝ)⁻¹) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hX.runs,
    eventually_gt_atTop (0:ℕ)] with n v p
  have u := (observation p ht).1
  rw [zero_div] at u
  have y := Ioo_subset_Icc_self u
  have e := v.2.totalSlope _ y
  rw [frozen_profile Y p ht,Int.cast_natCast] at e
  have a := (trace_smooth (height_pattern D W.control.base W.cycle W.δ) v.1 y)
  rw [Int.cast_natCast] at a
  exact ⟨(v.2.total.space _ u).of_le (by decide),a.of_le (by decide),e⟩

theorem release_small (p : 0<ε) :
    ∀ᶠ n : ℕ in atTop, let v := atTime (train D Y r) t n
      (∀ x, ‖deriv v x‖≤ε) ∧ ∀ x, ‖deriv (deriv v) x‖≤ε := by
  have b := hX.original.paired
  filter_upwards [b.vanish ht 1 p,b.vanish ht 2 p] with n e a
  rw [iteratedDeriv_one] at e
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at a
  exact ⟨fun x => (e x).le,fun x => (a x).le⟩

end

/-! ## Quadratic growth and its exact coefficient for the actual comparison curves -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Comparison Macroscopic
variable {h v : ℝ → ℂ} {R ε : ℝ}
open Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A r F G : ℝ} {X₀ X U : Comparison.Sequence}
  {D : Branch} {W : Background Y A 0}
variable (hX : Linked D W r (j+1) X₀ X U F G) (ht : t∈Ioo A 0)
include hX ht

theorem matched :
    Repeat.Match (deriv (Y t)) (atTime (positivePart X) t) := by
  have g := Ioo_subset_Icc_self ht
  have d := smooth_slice (W.control.base.smooth _ g)
  have p := W.control.base.regular _ g
  obtain ⟨K,_,k⟩ := accuracy d
  refine ⟨d.continuous_deriv (by decide),p,
    (traces hX ht).mono (fun _ h => h.1),fun δ l => ?_⟩
  have e : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have b := ((e.const_mul G).add (e.const_mul K)).add_const (δ/2)
  rw [mul_zero,mul_zero,zero_add,zero_add] at b
  filter_upwards [traces hX ht,release_small hX ht (half_pos l),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    b.eventually_lt_const (half_lt_self l)] with n u a i r s v
  have m := (k n i).transfer u.1 ((regular d n).of_le (by decide)) u.2.1 u.2.2 a.1 a.2 s v
  rw [dist_comm,Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
  exact ⟨m.1.trans_lt r,m.2.trans_lt r⟩

theorem limits :
    Tendsto (fun n : ℕ => Repeat.length (initialCurve X t n)) atTop
      (𝓝 (Repeat.length (Y t)/drift)) ∧
    Tendsto (fun n : ℕ => Repeat.energy (initialCurve X t n)/(n:ℝ)^2) atTop
      (𝓝 (Repeat.coefficient (deriv (Y t)))) ∧
    0 < Repeat.coefficient (deriv (Y t)) ∧
    Tendsto (fun n : ℕ => Repeat.energy (initialCurve X t n)) atTop atTop := by
  have h := matched hX ht
  simp only [initialCurve_eq,Orbit.reduced]
  exact ⟨h.both.1,h.energy_limit,h.positive,h.divergence⟩

end

end InitialEnergy

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.InitialEnergy.first
#print axioms MigrationGeometry.Carrier.InitialEnergy.second
#print axioms MigrationGeometry.Carrier.InitialEnergy.regular
#print axioms MigrationGeometry.Carrier.InitialEnergy.simultaneous
#print axioms MigrationGeometry.Carrier.InitialEnergy.accuracy
#print axioms MigrationGeometry.Carrier.InitialEnergy.slope_formula
#print axioms MigrationGeometry.Carrier.InitialEnergy.bend_formula
#print axioms MigrationGeometry.Carrier.InitialEnergy.Accuracy.transfer
#print axioms MigrationGeometry.Carrier.InitialEnergy.frozen_profile
#print axioms MigrationGeometry.Carrier.InitialEnergy.traces
#print axioms MigrationGeometry.Carrier.InitialEnergy.release_small
#print axioms MigrationGeometry.Carrier.InitialEnergy.matched
#print axioms MigrationGeometry.Carrier.InitialEnergy.limits
