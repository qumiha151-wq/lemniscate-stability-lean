import SolitonClassification.NearMinimum.ReflectedCuts

/-! # Reflected pure expanders attain the sharp logarithmic coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Excess
variable {J M : ℝ}

theorem transverse (i : 0≤s) (b : s-p.z.R^3≤U) (j : 0≤U) :
    |(p.z.x.X s).im-s*sin p.z.β|≤trackCost L+2*U := by
  have e : |(p.z.x.X s).im-s*sin p.z.β|≤‖p.z.x.off p.z.β s‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Shot.off,Complex.sub_im,Complex.im_ofReal_mul,unitDir,Complex.exp_ofReal_mul_I_im]
  apply e.trans
  have a : ∀ u ∈ Icc 0 (p.z.R^3), ‖p.z.x.off p.z.β u‖≤trackCost L :=
    p.z.passage.mark.tracking p.z.passage.large.twice p.z.passage.initial
  rcases le_total s (p.z.R^3) with l|l
  · exact (a s ⟨i,l⟩).trans (le_add_of_nonneg_right (by positivity))
  have k := a (p.z.R^3) ⟨(pow_pos p.z.pos 3).le,le_rfl⟩
  have w := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=p.z.R^3) (b:=s) (f':=fun u => p.z.x.T u-unitDir p.z.β) (C:=2)
    (fun u _ => (p.z.x.doff p.z.β u).hasDerivWithinAt)
    (fun u _ => (norm_sub_le _ _).trans (by rw [Shot.norm_T,unit_norm];norm_num))
    s (right_mem_Icc.mpr l)
  exact (norm_le_norm_sub_add _ (p.z.x.off p.z.β (p.z.R^3))).trans (by linarith only [w,k,b])

theorem sin_bound (p : Branch L q c) : 2/π* |p.z.β|≤|sin p.z.β| := by
  have h : |p.z.β|≤π/2 := by
    linarith only [p.z.beta_bound,p.z.passage.mark.size,pi_gt_three]
  apply (Real.mul_le_sin (abs_nonneg _) h).trans
  rcases le_total 0 p.z.β with j|j
  · rw [abs_of_nonneg j]; exact le_abs_self _
  rw [abs_of_nonpos j,Real.sin_neg]
  exact neg_le_abs _

end Branch
end Pure

end

/-! ## The physical scales of transverse and longitudinal errors -/

section
namespace Pure
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}
open Excess

theorem mesh_sizes {p : Profile} (h : 1≤p.A) :
    1≤p.A*Excess.mesh p ∧ Excess.mesh p≤1 := by
  have a := p.Ap
  have b := Excess.mesh_pos p
  have c := raise_pos p
  have d : 1≤raise p := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) c.le
    rw [raise_cube,one_pow]
    exact one_le_pow₀ h
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [mul_pow,mul_comm,mesh_stress,one_pow]
    exact d
  rw [Excess.mesh,inv_le_one₀ c]
  exact d

end Pure

end

/-! ## Transverse cancellation restores the bearing at the stress scale -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Excess
variable {J M : ℝ}

def widthCost (L C B J : ℝ) := trackCost L+2*extra C B J

theorem transverse_scale (v : 0<B) (k : Control p.z B) (j : 1≤J)
    (u : p.profile.A≤J*p.z.R^3) (a : 1≤p.profile.A) (i : s∈Icc 0 p.half)
    (h : Cut p.profile C s) :
    |(p.z.x.X s).im-s*sin p.z.β| ≤ widthCost L C B J*(p.profile.A*Excess.mesh p.profile) := by
  have l : 0<L := by linarith only [p.z.passage.mark.start]
  have e : 0<J := by linarith only [j]
  have r := p.profile.Ap
  have m := Excess.mesh_pos p.profile
  have b : 0≤extra C B J := by unfold extra; positivity
  have x := mesh_sizes a
  refine (p.transverse i.1 (p.beyond v k u i.2 h) (by positivity)).trans ?_
  have y := mul_le_mul_of_nonneg_left x.1 (by unfold trackCost; positivity : 0≤trackCost L)
  have z := mul_le_mul_of_nonneg_left x.2
    (by positivity : 0≤extra C B J*(p.profile.A*Excess.mesh p.profile))
  unfold widthCost
  linarith only [y,z]

def angleCost (L C B J : ℝ) := π/2*((94*D*C+2*widthCost L C B J)/D)

theorem bearing (v : 0<B) (k : Control p.z B) (j : 1≤J)
    (u : p.profile.A≤J*p.z.R^3) (a : 1≤p.profile.A)
    (i : s∈Icc 0 p.half) (f : Cut p.profile C s)
    (o : t∈Icc 0 p.half) (g : Cut p.profile C t)
    (r : D*p.profile.A≤s+t)
    (h : |(p.z.x.X s).im+(p.z.x.X t).im|≤94*D*C*p.profile.A*Excess.mesh p.profile) :
    |p.z.β|≤angleCost L C B J*Excess.mesh p.profile := by
  have y := p.transverse_scale v k j u a i f
  have z := p.transverse_scale v k j u a o g
  have m := p.profile.Ap
  have l := D_pos
  have b : |(s+t)*sin p.z.β|≤(94*D*C+2*widthCost L C B J)*p.profile.A*Excess.mesh p.profile := by
    rw [abs_le] at h y z ⊢
    constructor <;> linarith only [h.1,h.2,y.1,y.2,z.1,z.2]
  rw [abs_mul,abs_of_nonneg (add_nonneg i.1 o.1)] at b
  have d := (mul_le_mul_of_nonneg_right r (abs_nonneg _)).trans b
  have e := (mul_le_mul_of_nonneg_left p.sin_bound (mul_pos l m).le).trans d
  unfold angleCost
  field_simp at e ⊢
  linarith only [e]

end Branch
end Pure

end

/-! ## Length up to either of the two radial cuts -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Excess
variable {J M : ℝ}

def halfCost (L C B J : ℝ) :=
  2500*D*C^3+5* |angleCost L C B J|+(16+32*L^4)*J+2*extra C B J

theorem half_cost (v : 0<B) (k : Control p.z B) (j : 1≤J)
    (u : p.profile.A≤J*p.z.R^3) (a : 1≤p.profile.A) (i : s≤p.half)
    (h : Cut p.profile C s) (w : |p.z.β|≤angleCost L C B J*Excess.mesh p.profile) :
    s≤p.profile.A*D+halfCost L C B J*(p.profile.A*Excess.mesh p.profile^2) := by
  have e : 0<J := by linarith only [j]
  have r := p.profile.Ap
  have m := Excess.mesh_pos p.profile
  have b : 0≤extra C B J := by unfold extra; positivity
  have f := p.radial_extension (p.beyond v k u i h) (by positivity)
  have t := mul_le_mul_of_nonneg_left (Departure.radial_scale p.z.pos j u)
    (by positivity : 0≤16+32*L^4)
  rw [←mul_div_assoc,mul_one] at t
  have y := mul_le_mul_of_nonneg_left (mesh_sizes a).1
    (by positivity : 0≤|angleCost L C B J| *Excess.mesh p.profile)
  have l := w.trans (mul_le_mul_of_nonneg_right (le_abs_self _) m.le)
  have d := h.distance
  rw [p.position] at d
  unfold halfCost
  linarith only [f,t,p.deficit,l,y,d]

theorem outside_cost (v : 0<B) (k : Control p.z B) (j : 1≤J)
    (u : p.profile.A≤J*p.z.R^3) (a : 1≤p.profile.A) (l : initialCost L<raise p.profile)
    (h : Narrow p.profile C) (b : p.profile.length<2*spanTime p.profile C)
    (r : D<p.profile.length-spanTime p.profile C) :
    p.profile.length-spanTime p.profile C≤2*D+2*halfCost L C B J*Excess.mesh p.profile^2 := by
  obtain ⟨s,t,i,o,f,g,w,y⟩ := p.paired l h b
  have x := p.profile.Ap
  have z : p.profile.length=p.length/p.profile.A := rfl
  rw [z,lt_sub_iff_add_lt,lt_div_iff₀ x] at r
  have e := p.bearing v k j u a i f o g (by linarith only [w,r]) y
  have h₁ := p.half_cost v k j u a i.2 f e
  have h₂ := p.half_cost v k j u a o.2 g e
  rw [z,sub_le_iff_le_add,div_le_iff₀ x]
  linarith only [w,h₁,h₂]

end Branch
end Pure

end

/-! ## Sharp logarithmic length for the pure half-cycle sequence -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}
open Excess
namespace BranchFamily
variable (d : BranchFamily L q c)

theorem common_bound (h : ∀ᶠ n in atTop, Narrow (d.p n).profile C) :
    ∃ T : ℝ, ∀ᶠ n in atTop, (d.p n).profile.length-spanTime (d.p n).profile C≤
      2*D+T*Excess.mesh (d.p n).profile^2 := by
  obtain ⟨B,v,k⟩ := family_control d
  let J := 1+1/√(3*γ)
  have j : 1≤J := le_add_of_nonneg_right (by positivity)
  have i := d.amplitude.eventually_lt_const (show 1/√(3*γ)<J by unfold J;linarith)
  have a : Tendsto (fun n => raise (d.p n).profile) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp d.large_A
  have g := d.critical
  have m := g.span_leading h
  have e : 0<2*(2*halfTime)-minLength := by linarith only [length_gap]
  have r : D<minLength-2*halfTime := by unfold minLength;linarith only [D_pos]
  refine ⟨2*Branch.halfCost L C B J,?_⟩
  filter_upwards [k,h,i,a.eventually (eventually_gt_atTop (initialCost L)),
    d.large_A.eventually (eventually_ge_atTop 1),
    ((m.const_mul 2).sub g.leading).eventually (lt_mem_nhds e),
    (g.leading.sub m).eventually (lt_mem_nhds r)] with n y z t l f b w
  exact (d.p n).outside_cost v y j ((div_lt_iff₀ (pow_pos (d.p n).z.pos 3)).mp t).le
    f l z (sub_pos.mp b) w

theorem negligible_loss
    (c : ∀ᶠ n in atTop, Narrow (d.p n).profile C) :
    Tendsto (fun n => Excess.loss (d.p n).profile C/Excess.gauge (d.p n).profile) atTop (𝓝 0) := by
  obtain ⟨T,u⟩ := common_bound d c
  have g := d.critical
  have k := (mesh_negligible g.high).const_mul (T+2600*D*C^3)
  rw [mul_zero] at k
  have j := d.large_A.eventually (eventually_gt_atTop (1:ℝ))
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [j,g.fits c] with n l i
    exact div_nonneg (loss_nonneg i.le) (gauge_pos l).le
  filter_upwards [c,j,u] with n f l b
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (gauge_pos l).le
  unfold loss
  linarith only [b,f.chord_projection]

theorem sharp :
    Tendsto (fun n => Excess.ratio (d.p n).profile) atTop (𝓝 logCoefficient) := by
  obtain ⟨C,c⟩ := d.critical.narrow.exists
  exact (d.critical.attainment c).mpr (negligible_loss d c)

theorem vanishing : Vanishing (fun n => (d.p n).profile) :=
  vanishing_of_ratio d.large_A d.sharp

end BranchFamily
end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.sin_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.mesh_sizes
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.bearing
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.half_cost
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.outside_cost
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.sharp
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.vanishing
