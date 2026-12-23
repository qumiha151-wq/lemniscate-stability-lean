import Migration.ContinuationUniform

/-! # Uniform local existence in a prescribed winding class -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m t r s : ℝ} {hh : 0 < h} {x y : Spectrum h} {d : Data}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

/-- In the angle m x + f, the entire winding contribution to the first
derivative lies at frequency zero. -/
def meanSlope (h m : ℝ) : Spectrum h :=
  lp.single 1 (0:ℤ) (ContinuousMap.const _ (m:ℂ))

theorem mean_bound (h m : ℝ) : ‖meanSlope h m‖ ≤ |m| := by
  rw [meanSlope,lp.norm_single zero_lt_one]
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
  intro t
  exact (Complex.norm_real m).le.trans (Real.norm_eq_abs m).le

theorem mean_moments (h m : ℝ) (j : ℕ) : HasMoment j (meanSlope h m) := by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (Set.finite_singleton (0:ℤ))
  intro n p
  by_contra k
  exact p (by simp only [meanSlope,lp.single_apply_ne _ _ _ (show n ≠ 0 from k),norm_zero,mul_zero])

theorem mean_real (h m : ℝ) : reflect (meanSlope h m) = meanSlope h m := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  change conj (meanSlope h m (-n) t) = meanSlope h m n t
  by_cases k : n = 0
  · simp [meanSlope,k]
  rw [meanSlope,lp.single_apply_ne _ _ _ (neg_ne_zero.mpr k),lp.single_apply_ne _ _ _ k]
  exact map_zero _

theorem mean_field (h m : ℝ) (t : Icc (0:ℝ) h) (s : ℝ) :
    Field.field (meanSlope h m) t s = (m:ℂ) := by
  rw [Field.field,tsum_eq_single (0:ℤ)]
  · simp [Field.term,meanSlope,Field.wave]
  intro n i
  rw [Field.term,meanSlope,lp.single_apply_ne _ _ _ i]
  exact zero_mul _

def tilt (m : ℝ) (x : Spectrum h) := Field.tangentRate x + meanSlope h m
def quadratic (m : ℝ) (x : Spectrum h) := product (tilt m x) (tilt m x)
def stressModes (m : ℝ) (x : Spectrum h) :=
  product (Field.secondRate x) (Field.secondRate x) +
    (-1/2:ℝ) • product (quadratic m x) (quadratic m x)
def forcing (m : ℝ) (x : Spectrum h) :=
  (-(5/2):ℝ) • product (quadratic m x) (Field.secondRate x) +
    product (tilt m x) (Field.primitive (stressModes m x))

theorem moments (m : ℝ) (a : HasMoment j x) : HasMoment j (forcing m x) := by
  have v := (a.multiplier firstSymbol firstSmall).add (mean_moments h m j)
  have w := a.multiplier secondSymbol secondSmall
  have vv := v.product v
  exact ((vv.product w).scale _).add
    (v.product (((w.product w).add ((vv.product vv).scale _)).multiplier primitiveSymbol primitiveSmall))

theorem forcing_real (m : ℝ) (x : Spectrum h) : reflect (forcing m x) = forcing m (reflect x) := by
  have p₁ (n:ℤ) : conj (firstSymbol (-n))=firstSymbol n := by
    simp [firstSymbol]
    ring
  have p₂ (n:ℤ) : conj (secondSymbol (-n))=secondSymbol n := by
    simp [secondSymbol]
  have pD (n:ℤ) : conj (primitiveSymbol (-n))=primitiveSymbol n := by
    simp [primitiveSymbol]
  simp only [forcing,tilt,quadratic,stressModes,Field.tangentRate,Field.secondRate,
    Field.primitive,mean_real,reflect_add,reflect_real_smul,reflect_product,
    reflect_multiplier firstSymbol firstSmall p₁,reflect_multiplier secondSymbol secondSmall p₂,
    reflect_multiplier primitiveSymbol primitiveSmall pD]

end

/-! ## A nonlinear estimate uniform in the time interval -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m t r s : ℝ} {hh : 0 < h} {x y : Spectrum h} {d : Data}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

structure Bounds (R : ℝ) (N : Spectrum h→Spectrum h) (M C : ℝ) : Prop where
  size : ∀x, ‖x‖≤R → ‖N x‖≤M
  change : ∀x y, ‖x‖≤R → ‖y‖≤R → ‖N x-N y‖≤C*‖x-y‖

theorem Bounds.prod {R M K A B : ℝ} {N P : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (q : Bounds R P K B) (hm : 0≤M) (_hk : 0≤K) :
    Bounds R (fun x=>product (N x) (P x)) (M*K) (M*B+A*K) := by
  constructor
  · intro x hx;exact (product_norm ..).trans (mul_le_mul (p.size x hx) (q.size x hx) (norm_nonneg _) hm)
  · intro x y hx hy
    apply (product_change ..).trans
    calc
      _ ≤ M*(B*‖x-y‖)+(A*‖x-y‖)*K := add_le_add
        (mul_le_mul (p.size x hx) (q.change x y hx hy) (norm_nonneg _) hm)
        (mul_le_mul (p.change x y hx hy) (q.size y hy) (norm_nonneg _)
          ((norm_nonneg _).trans (p.change x y hx hy)))
      _ = _ := by ring

theorem Bounds.plus {R M K A B : ℝ} {N P : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (q : Bounds R P K B) :
    Bounds R (fun x=>N x+P x) (M+K) (A+B) := by
  constructor
  · intro x hx;exact (norm_add_le ..).trans (add_le_add (p.size x hx) (q.size x hx))
  · intro x y hx hy;rw [show N x+P x-(N y+P y)=(N x-N y)+(P x-P y) by abel,add_mul]
    exact (norm_add_le ..).trans (add_le_add (p.change x y hx hy) (q.change x y hx hy))

theorem Bounds.scale {R M A : ℝ} {N : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (c : ℝ) : Bounds R (fun x=>c • N x) (|c| * M) (|c| * A) := by
  constructor
  · intro x hx;rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (p.size x hx) (abs_nonneg _)
  · intro x y hx hy;rw [←smul_sub c (N x) (N y),norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.change x y hx hy) (abs_nonneg _)

theorem Bounds.mult {R M A : ℝ} {N : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (w : ℤ→ℂ) (hw : ∀n,‖w n‖≤1) :
    Bounds R (fun x=>multiplier w hw (N x)) M A :=
  ⟨fun x hx=>(multiplier_bound ..).trans (p.size x hx),
   fun x y hx hy=>(multiplier_change ..).trans (p.change x y hx hy)⟩

/-- A common polynomial bound, with |m| included only in the size.
The difference of the winding terms vanishes. -/
theorem force_bounds (m : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    Bounds (h:=h) R (forcing m) ((7*(R+|m|)^3+(R+|m|)^5)/2)
      ((21*(R+|m|)^2+5*(R+|m|)^4)/2) := by
  have w₀ : 0 ≤ R+|m| := add_nonneg hr (abs_nonneg m)
  have v : Bounds (h:=h) R (tilt m) (R+|m|) 1 := by
    constructor
    · intro x k
      exact (norm_add_le ..).trans (add_le_add ((multiplier_bound ..).trans k) (mean_bound ..))
    intro x y _ _
    rw [tilt,tilt,add_sub_add_right_eq_sub,one_mul]
    exact multiplier_change ..
  have w : Bounds (h:=h) R Field.secondRate (R+|m|) 1 :=
    ⟨fun _ k => (multiplier_bound ..).trans (k.trans (le_add_of_nonneg_right (abs_nonneg m))),
      fun _ _ _ _ => by rw [one_mul]; exact multiplier_change ..⟩
  have v₂ := v.prod v w₀ w₀
  have p := (w.prod w w₀ w₀).plus ((v₂.prod v₂ (by positivity) (by positivity)).scale (-1/2))
  have z := ((v₂.prod w (by positivity) w₀).scale (-(5/2))).plus
    (v.prod (p.mult primitiveSymbol primitiveSmall) w₀ (by positivity))
  constructor
  · intro x k
    apply (z.size x k).trans_eq
    norm_num
    ring
  intro x y l q
  apply (z.change x y l q).trans_eq
  apply congrArg (fun c : ℝ => c*‖x-y‖)
  norm_num
  ring

end

/-! ## The angular equation admits a common local time in every winding class -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m t r s : ℝ} {hh : 0 < h} {x y : Spectrum h} {d : Data}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

def stepMap (hh : 0 < h) (m : ℝ) (d : Data) (x : Spectrum h) :=
  heat h d + lift hh (forcing m x)

theorem reality (hh : 0 < h) (m : ℝ) (d : Data) (x : Spectrum h) :
    reflect (stepMap hh m d x) = stepMap hh m (reflectData d) (reflect x) := by
  rw [stepMap,reflect_add,reflect_heat,reflect_lift,forcing_real]
  rfl

theorem step_change {R : ℝ} (m : ℝ) (hh : 0<h) (hR : 0≤R) (d : Data)
    {x y : Spectrum h} (hx : ‖x‖≤R) (hy : ‖y‖≤R) :
    ‖stepMap hh m d x-stepMap hh m d y‖≤
      ((h+Real.sqrt h)*((21*(R+|m|)^2+5*(R+|m|)^4)/2))*‖x-y‖ := by
  rw [stepMap,stepMap,add_sub_add_left_eq_sub,mul_assoc]
  exact (lift_change ..).trans
    (mul_le_mul_of_nonneg_left ((force_bounds m hR).change x y hx hy) (by positivity))

theorem unique_step {R : ℝ} (m : ℝ) (hh : 0<h) (hr : 0≤R) (d : Data)
    (room : ‖d‖+(h+Real.sqrt h)*((7*(R+|m|)^3+(R+|m|)^5)/2)≤R)
    (small : (h+Real.sqrt h)*((21*(R+|m|)^2+5*(R+|m|)^4)/2)<1) :
    ∃! x : Spectrum h, ‖x‖≤R ∧ stepMap hh m d x=x := by
  let K : ℝ≥0 := ⟨(h+Real.sqrt h)*((21*(R+|m|)^2+5*(R+|m|)^4)/2),by positivity⟩
  let S := Metric.closedBall (0:Spectrum h) R
  have mem {x:Spectrum h} : x∈S ↔ ‖x‖≤R := by simp [S,Metric.mem_closedBall]
  have maps : MapsTo (stepMap hh m d) S S := by
    intro x hx;apply mem.mpr
    exact ((norm_add_le ..).trans (add_le_add (heat_norm h d) ((lift_bound ..).trans
      (mul_le_mul_of_nonneg_left ((force_bounds m hr).size x (mem.mp hx)) (by positivity))))).trans room
  have contracting : ContractingWith K (maps.restrict (stepMap hh m d) S S) :=
    ⟨small,LipschitzWith.of_dist_le_mul (fun x y=>by
      change dist (stepMap hh m d x) (stepMap hh m d y)≤(K:ℝ)*dist (x:Spectrum h) y
      simp only [dist_eq_norm,K]
      exact step_change m hh hr d (mem.mp x.property) (mem.mp y.property))⟩
  obtain ⟨x,hx,fx,_,_⟩:=contracting.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps
    (x:=(0:Spectrum h)) (mem.mpr (by simpa using hr)) (edist_ne_top (0:Spectrum h) (stepMap hh m d 0))
  refine ⟨x,⟨mem.mp hx,fx⟩,?_⟩
  rintro y ⟨hy,fy⟩
  have hxy:=step_change m hh hr d hy (mem.mp hx)
  rw [fy,fx.eq] at hxy
  by_contra ne
  exact (not_lt_of_ge hxy) (by linarith only [mul_lt_mul_of_pos_right small (norm_pos_iff.mpr (sub_ne_zero.mpr ne))])

/-- A uniform positive native time for all smooth data with bounded
periodic part and a prescribed linear increment. -/
theorem common_time (m : ℝ) {D : ℝ} (hd : 0 ≤ D) :
    ∃ h : ℝ, ∃ hh : 0 < h, ∀ d : Data, ‖d‖ ≤ D → (∀ n, conj (d (-n)) = d n) →
    ∃ x : Spectrum h, stepMap hh m d x = x ∧
      ∀ (n : ℤ) (t : Icc (0:ℝ) h), conj (x (-n) t) = x n t := by
  let R := D + 1
  have hr : 0 ≤ R := by unfold R; positivity
  let M := (7*(R+|m|)^3+(R+|m|)^5)/2
  let K := (21*(R+|m|)^2+5*(R+|m|)^4)/2
  have hm : 0 ≤ M := by unfold M; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  let C := 1 + M + K
  have hc : 1 ≤ C := by unfold C; linarith
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  let s := 1/(4*C)
  have hs : 0 < s := by unfold s; positivity
  have eq : s*(4*C) = 1 := by unfold s; field_simp [hp.ne']
  have hs1 : s ≤ 1 := by nlinarith only [eq, mul_nonneg hs.le (sub_nonneg.mpr hc)]
  have small : (s^2+Real.sqrt (s^2))*C < 1 := by
    rw [Real.sqrt_sq hs.le]
    have h₂ : s^2+s ≤ 2*s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
    linarith only [eq, mul_le_mul_of_nonneg_right h₂ hp.le]
  have hh := sq_pos_of_pos hs
  refine ⟨s^2, hh, ?_⟩
  intro d hnorm hsym
  have bound {x : ℝ} (hx : x ≤ C) : (s^2+Real.sqrt (s^2))*x < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity)) small
  have room : ‖d‖+(s^2+Real.sqrt (s^2))*M ≤ R :=
    (add_le_add hnorm (bound (show M ≤ C by unfold C; linarith)).le)
  obtain ⟨x,hx,unique⟩ := unique_step m hh hr d room (bound (show K ≤ C by unfold C; linarith))
  have he : reflectData d = d := Subtype.ext (funext hsym)
  have fixed : stepMap hh m d (reflect x) = reflect x := by
    rw [← he, ← reality, hx.2]
  have rx : reflect x = x := unique _ ⟨(reflect_norm x).le.trans hx.1, fixed⟩
  exact ⟨x, hx.2, fun n t => congrArg (fun z : Spectrum (s^2) => z n t) rx⟩

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.mean_field
#print axioms MigrationGeometry.Carrier.Ordinary.moments
#print axioms MigrationGeometry.Carrier.Ordinary.forcing_real
#print axioms MigrationGeometry.Carrier.Ordinary.force_bounds
#print axioms MigrationGeometry.Carrier.Ordinary.reality
#print axioms MigrationGeometry.Carrier.Ordinary.unique_step
#print axioms MigrationGeometry.Carrier.Ordinary.common_time
