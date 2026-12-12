import Migration.QuarterCoordinates

noncomputable section
open Set
open scoped NNReal
namespace MigrationGeometry.RestartDuhamel.Quarter
variable {h K : ℝ}

/-- The defect of the archived path at its own launch data, and the
two-point estimate for the nonlinear heat integral on the full path ball. -/
structure StepBounds (hh : 0<h) (hk : 1≤K) (a : Spectrum h) (R D L : ℝ) : Prop where
  defect : ‖encode hk (picard hh (slice a ⟨0,le_rfl,hh.le⟩) a-a)‖≤D
  change : ∀ x y : Spectrum h, ‖encode hk (x-a)‖≤R → ‖encode hk (y-a)‖≤R →
    ‖encode hk (lift hh (angleRhs x)-lift hh (angleRhs y))‖≤L*‖encode hk (x-y)‖

private theorem heat_difference (hh : 0<h) (d e : Data) (x : Spectrum h) :
    picard hh d x-picard hh e x=heat h d-heat h e := by unfold picard; abel

private theorem nonlinear_difference (hh : 0<h) (d : Data) (x y : Spectrum h) :
    picard hh d x-picard hh d y=lift hh (angleRhs x)-lift hh (angleRhs y) := by unfold picard; abel

private theorem ball_solution {V : Type*} [MetricSpace V] [CompleteSpace V] (G : V → V) (c : V)
    {R B L : ℝ} (r : 0≤R) (l : 0≤L) (small : L<1) (room : L*R+B≤R)
    (lip : ∀ z w, dist z c≤R → dist w c≤R → dist (G z) (G w)≤L*dist z w)
    (res : dist (G c) c≤B) :
    ∃ z, G z=z ∧ dist z c≤B/(1-L) ∧ dist z c≤R ∧ ∀u,G u=u → dist u c≤R → u=z := by
  let S := Metric.closedBall c R
  have center : c∈S := Metric.mem_closedBall_self r
  have maps : MapsTo G S S := by
    intro z hz
    apply (dist_triangle _ (G c) c).trans
    exact (add_le_add (lip _ _ hz center) res).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) l) (le_refl B)).trans room)
  let k : ℝ≥0 := ⟨L,l⟩
  have contraction : ContractingWith k (maps.restrict G S S) :=
    ⟨small,LipschitzWith.of_dist_le_mul (fun z w => lip _ _ z.property w.property)⟩
  obtain ⟨z,hz,fz,_,_⟩ := contraction.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps
    (x:=c) center (edist_ne_top _ _)
  have step := (dist_triangle (G z) (G c) c).trans (add_le_add (lip _ _ hz center) res)
  rw [fz.eq] at step
  refine ⟨z,fz.eq,(le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [step]),hz,?_⟩
  intro u fu hu
  have t := lip u z hu hz
  rw [fu,fz.eq] at t
  by_contra ne
  have strict := mul_lt_mul_of_pos_right small (dist_pos.mpr ne)
  rw [one_mul] at strict
  exact (not_lt_of_ge t) strict

/-- A validated fixed point for the underlying, unmodified Picard equation
on a prescribed interval. The input may differ from the archived start. -/
theorem validated_step (hh : 0<h) (hk : 1≤K) (d : Data) (a : Spectrum h)
    {R D L E : ℝ} (r : 0≤R) (l : 0≤L) (small : L<1)
    (start : ‖encode hk (d-slice a ⟨0,le_rfl,hh.le⟩)‖≤E)
    (bound : StepBounds hh hk a R D L) (room : L*R+(E+D)≤R) :
    ∃ x : Spectrum h, picard hh d x=x ∧ ‖encode hk (x-a)‖≤(E+D)/(1-L) ∧
      ‖encode hk (x-a)‖≤R ∧
      ∀ y, picard hh d y=y → ‖encode hk (y-a)‖≤R → y=x := by
  let c := encode hk a
  let G := fun z : Spectrum h => encode hk (picard hh d (decode hk z))
  let d₀ := slice a ⟨0,le_rfl,hh.le⟩
  have distG (z w : Spectrum h) (hz : dist z c≤R) (hw : dist w c≤R) : dist (G z) (G w)≤L*dist z w := by
    have inside {u : Spectrum h} (hu : dist u c≤R) : ‖encode hk (decode hk u-a)‖≤R := by
      rw [encode_sub,encode_decode]
      exact (dist_eq_norm u c) ▸ hu
    change dist (encode hk (picard hh d (decode hk z))) (encode hk (picard hh d (decode hk w)))≤_
    rw [dist_eq_norm,←encode_sub,nonlinear_difference]
    have ch := bound.change _ _ (inside hz) (inside hw)
    simpa only [encode_sub,encode_decode,dist_eq_norm] using ch
  have atCenter : dist (G c) c≤E+D := by
    change dist (encode hk (picard hh d (decode hk (encode hk a)))) (encode hk a)≤_
    rw [decode_encode]
    apply (dist_triangle _ (encode hk (picard hh d₀ a)) _).trans
    simp only [dist_eq_norm,←encode_sub,heat_difference]
    exact add_le_add ((heat_error hk d d₀).trans start) bound.defect
  obtain ⟨z,fz,tight,hz,unique⟩ := ball_solution G c r l small room distG atCenter
  have idz : encode hk (decode hk z-a)=z-c := by rw [encode_sub,encode_decode]
  refine ⟨decode hk z,?_,?_,?_,?_⟩
  · have p := congrArg (decode hk) fz
    simpa only [G,decode_encode] using p
  · rwa [idz,←dist_eq_norm]
  · rw [idz,←dist_eq_norm]
    exact hz
  · intro y fy yr
    have hy : dist (encode hk y) c≤R := by
      rw [encode_sub,←dist_eq_norm] at yr
      exact yr
    have gy : G (encode hk y)=encode hk y := by simp only [G,decode_encode,fy]
    have same := unique _ gy hy
    simpa only [decode_encode] using congrArg (decode hk) same

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.validated_step
