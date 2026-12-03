import SolitonClassification.RationalSeamAnnulusLimit

noncomputable section
open Set Metric Filter Complex ClosedSimilarity.SixfoldSector
open scoped Topology
namespace ClosedSimilarity.SeamAnnulus

theorem point_on_ray (w : ℂ) {r : ℝ} (hr : 0≤r) :
    ∃v : ℂ,‖v‖=r ∧ dist w v=|‖w‖-r| := by
  refine ⟨(r:ℂ)*phase w.arg,by simp [phase,abs_of_nonneg hr],?_⟩
  have polar : (‖w‖:ℂ)*phase w.arg=w := Complex.norm_mul_exp_arg_mul_I _
  calc dist w ((r:ℂ)*phase w.arg)=dist ((‖w‖:ℂ)*phase w.arg) ((r:ℂ)*phase w.arg) := by rw [polar]
    _=|‖w‖-r| := by
      rw [dist_eq_norm,←sub_mul,norm_mul,show ‖phase w.arg‖=1 by simp [phase],mul_one,
        ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

/-- Approximate radial coverage of the limiting disk is sufficient.
No convergence of minimizers or maximizers of radius is needed. -/
theorem disk_hausdorff_of_radial_approx (S : Set ℂ) {R ε : ℝ} (R0 : 0≤R) (e0 : 0≤ε)
    (q : ℕ) (hq : 0<q) (outer : ∀u∈S,‖u‖≤R+ε)
    (sweep : ∀r∈Icc 0 R,∃u∈S,|‖u‖-r|≤ε)
    (rot : ∀u∈S,∀j : Fin q,phase ((j.val:ℝ)*(2*Real.pi/q))*u∈S) :
    hausdorffDist S (closedBall (0:ℂ) R)≤ε+Real.pi*R/q := by
  have ang : 0≤Real.pi*R/q := by positivity
  apply hausdorffDist_le_of_mem_dist (add_nonneg e0 ang)
  · intro u hu
    by_cases h : ‖u‖≤R
    · exact ⟨u,by simpa using h,by simpa only [dist_self] using add_nonneg e0 ang⟩
    · obtain ⟨v,vr,vd⟩:=point_on_ray u R0
      refine ⟨v,?_,?_⟩
      · simp [mem_closedBall,vr]
      · rw [vd,abs_of_nonneg (by linarith)]
        linarith [outer u hu]
  · intro w hw
    have wr : ‖w‖≤R := by simpa using hw
    obtain ⟨u,hu,close⟩:=sweep ‖w‖ ⟨norm_nonneg _,wr⟩
    obtain ⟨v,vr,vd⟩:=point_on_ray u (norm_nonneg w)
    obtain ⟨j,distGrid⟩:=equispaced_circle_approx q hq v w vr.symm
    let f:=phase ((j.val:ℝ)*(2*Real.pi/q))
    refine ⟨f*u,rot u hu j,?_⟩
    have de : dist (f*v) (f*u)=dist u v := by
      rw [dist_comm u v,dist_eq_norm,←mul_sub,norm_mul,show ‖f‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul,dist_eq_norm]
    have dr:= div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (vr.trans_le wr) Real.pi_pos.le)
      (Nat.cast_nonneg q : (0:ℝ)≤q)
    linarith [dist_triangle w (f*v) (f*u),distGrid.trans dr,vd.trans_le close]

theorem disk_hausdorff_of_arc_approx {z z₀ : ℝ → ℂ} {T γ R ε : ℝ}
    (step : ∀x,z (x+2*T)=phase γ*z x) (Tpos : 0<T) (reflect : ∀x,‖z (-x)‖=‖z x‖)
    {p : ℤ} {q : ℕ} (cop : p.natAbs.Coprime q) (hq : 0<q) (hol : (q:ℝ)*γ=(p:ℝ)*(2*Real.pi))
    (R0 : 0≤R) (e0 : 0≤ε)
    (limitBound : ∀x∈Icc 0 1,‖z₀ x‖≤R)
    (covered : ∀r∈Icc 0 R,∃x∈Icc (0:ℝ) 1,‖z₀ x‖=r)
    (close : ∀x∈Icc 0 1,|‖z (T*x)‖-‖z₀ x‖|≤ε) :
    hausdorffDist (range z) (closedBall (0:ℂ) R)≤ε+Real.pi*R/q := by
  apply disk_hausdorff_of_radial_approx _ R0 e0 q hq _ _ (rational_twist_grid_int step cop hq hol)
  · intro u hu
    have bound : ∀x∈Icc 0 T,‖z x‖∈Icc 0 (R+ε) := by
      intro x hx
      have v : x/T∈Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 Tpos.le,(div_le_one Tpos).mpr hx.2⟩
      have d:=close (x/T) v
      rw [show T*(x/T)=x by field_simp] at d
      exact ⟨norm_nonneg _,by linarith [le_abs_self (‖z x‖-‖z₀ (x/T)‖),limitBound _ v]⟩
    exact (full_radial_bounds Tpos step reflect bound hu).2
  · intro r hr
    obtain ⟨x,hx,eq⟩:=covered r hr
    exact ⟨_,mem_range_self (T*x),eq ▸ close x hx⟩

end ClosedSimilarity.SeamAnnulus
#print axioms ClosedSimilarity.SeamAnnulus.disk_hausdorff_of_arc_approx
