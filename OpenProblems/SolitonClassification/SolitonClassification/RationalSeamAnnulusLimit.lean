import SolitonClassification.SeamRotationGrid
import SolitonClassification.SeamAnnulusApprox

noncomputable section
open Set Metric Filter Complex ClosedSimilarity.SixfoldSector
open scoped Topology
namespace ClosedSimilarity.SeamAnnulus

theorem rational_twist_grid_int {z : ℝ → ℂ} {P γ : ℝ}
    (step : ∀s,z (s+P)=phase γ*z s) {p : ℤ} {q : ℕ} (cop : p.natAbs.Coprime q) (hq : 0<q)
    (hol : (q:ℝ)*γ=(p:ℝ)*(2*Real.pi)) :
    ∀u∈range z,∀j : Fin q,phase ((j.val:ℝ)*(2*Real.pi/q))*u∈range z := by
  cases p with
  | ofNat k => exact rational_twist_grid step cop hq (by simpa using hol)
  | negSucc k =>
    have back (s : ℝ) : z (s+ -P)=phase (-γ)*z s := by
      simpa using integer_rotated_translate step (-1) s
    apply rational_twist_grid back cop hq
    simp only [Int.cast_negSucc,Nat.cast_succ,Int.natAbs_negSucc] at hol ⊢
    linarith

theorem full_radial_bounds {z : ℝ → ℂ} {T γ a b : ℝ} (Tpos : 0<T)
    (step : ∀s,z (s+2*T)=phase γ*z s) (reflect : ∀s,‖z (-s)‖=‖z s‖)
    (bound : ∀s∈Icc 0 T,‖z s‖∈Icc a b) : range z⊆annulus a b := by
  rintro _ ⟨s,rfl⟩
  let P:=2*T
  have pos : 0<P := by dsimp [P];linarith
  let n:=⌊s/P⌋
  let x:=s-(n:ℝ)*P
  have lo : 0≤x := sub_nonneg.mpr ((le_div_iff₀ pos).mp (Int.floor_le _))
  have hi : x<P := by
    have h:= (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (s/P))
    dsimp only [x,n];linarith
  have shift (v : ℝ) (m : ℤ) : ‖z (v+(m:ℝ)*P)‖=‖z v‖ := by
    rw [integer_rotated_translate step,norm_mul,show ‖phase ((m:ℝ)*γ)‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  have eq : ‖z s‖=‖z x‖ := by
    have e:=shift x n
    rw [show x+(n:ℝ)*P=s by dsimp only [x];ring] at e
    exact e
  change ‖z s‖∈Icc a b
  rw [eq]
  by_cases small : x≤T
  · exact bound x ⟨lo,small⟩
  · have m:=shift (-x) 1
    rw [Int.cast_one,one_mul,reflect,show -x+P=P-x by ring] at m
    rw [←m]
    exact bound _ ⟨by linarith,by dsimp only [P];linarith⟩

theorem hausdorff_of_rational_arc {z : ℝ → ℂ} {T γ a b s t : ℝ}
    (step : ∀x,z (x+T)=phase γ*z x) {p q : ℕ} (cop : p.Coprime q) (hq : 0<q)
    (hol : (q:ℝ)*γ=(p:ℝ)*(2*Real.pi)) (inside : range z⊆annulus a b)
    (b0 : 0≤b) (st : s≤t) (c : ContinuousOn z (Icc s t))
    (ends : (‖z s‖≤a ∧ b≤‖z t‖) ∨ (‖z t‖≤a ∧ b≤‖z s‖)) :
    hausdorffDist (range z) (annulus a b)≤Real.pi*b/q :=
  annulus_hausdorff_le _ b0 q hq inside
    (radii_swept_by_arc st c (fun x _ => mem_range_self x) ends) (rational_twist_grid step cop hq hol)

theorem tendsto_disk_of_annulus_bounds {S : ℕ → Set ℂ} {a b : ℕ → ℝ} {q : ℕ → ℕ} {R : ℝ}
    (R0 : 0≤R) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 R))
    (hq : Tendsto (fun n => (q n:ℝ)) atTop atTop)
    (ordered : ∀ᶠ n in atTop,0≤a n ∧ a n≤b n)
    (bound : ∀ᶠ n in atTop,hausdorffDist (S n) (annulus (a n) (b n))≤Real.pi*b n/q n) :
    Tendsto (fun n => hausdorffDist (S n) (closedBall (0:ℂ) R)) atTop (𝓝 0) := by
  have inv : Tendsto (fun n=>((q n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq
  have ang := (((tendsto_const_nhds (x:=Real.pi)).mul hb).mul inv)
  have err := ha.max (hb.sub (tendsto_const_nhds (x:=R))).abs
  have zero : Tendsto (fun n=>Real.pi*b n/q n+max (a n) |b n-R|) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ang.add err
  apply squeeze_zero' (Eventually.of_forall fun _=>hausdorffDist_nonneg) _ zero
  filter_upwards [ordered,bound] with n ab d
  exact (hausdorff_to_disk_le _ ab.1 ab.2 R0).trans (add_le_add d le_rfl)

end ClosedSimilarity.SeamAnnulus
#print axioms ClosedSimilarity.SeamAnnulus.hausdorff_of_rational_arc
#print axioms ClosedSimilarity.SeamAnnulus.tendsto_disk_of_annulus_bounds
