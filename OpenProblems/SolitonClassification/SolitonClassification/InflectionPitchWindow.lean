import SolitonClassification.RadiusPotential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace ClosedSimilarity.PeriodicSupportProfile
open Set
variable {b L : ℝ} (z : PeriodicSupportProfile 1 b L)

theorem q_second_jet (s : ℝ) : HasDerivAt (fun t=>1+z.k t*z.p t)
    (z.v s*z.p s-z.k s^2*z.q s) s := by
  convert! ((z.dk s).mul (z.dp s)).const_add 1 using 1
  ring

theorem q_third_jet (s : ℝ) : HasDerivAt (fun t=>z.v t*z.p t-z.k t^2*z.q t)
    (-(b*z.p s+3*z.k s*z.v s)*z.q s-(z.p s^2+z.k s^2+3*z.k s^3*z.p s/2)) s := by
  convert! ((z.dv s).mul (z.dp s)).sub (((z.dk s).pow 2).mul (z.dq s)) using 1
  simp only [Pi.pow_apply]
  ring

private theorem lip {f g : ℝ→ℝ} {c d a t B : ℝ} (df : ∀x,HasDerivAt f (g x) x)
    (bd : ∀x∈Icc (c-d) (c+d),|g x|≤B) (ha : a∈Icc (c-d) (c+d)) (ht : t∈Icc (c-d) (c+d)) :
    |f t-f a|≤B*|t-a| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc (c-d) (c+d)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _=>(df x).hasDerivWithinAt) (fun x hx=>by simpa only [Real.norm_eq_abs] using bd x hx) ha ht

private theorem growing {f g : ℝ→ℝ} {d : ℝ} (dd : 0≤d) (df : ∀t,HasDerivAt f (g t) t)
    (bd : ∀t∈Icc 0 d,0≤g t) : f 0≤f d := by
  have inc : MonotoneOn f (Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _=>(df t).continuousAt.continuousWithinAt)
      (fun t _=>(df t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(df t).deriv]
    exact bd t (interior_subset ht)
  exact inc (left_mem_Icc.mpr dd) (right_mem_Icc.mpr dd) dd

private theorem symmetric_difference {f g h : ℝ→ℝ} {c d : ℝ} (dd : 0≤d)
    (df : ∀s,HasDerivAt f (g s) s) (dg : ∀s,HasDerivAt g (h s) s)
    (bd : ∀s∈Icc (c-d) (c+d),1/2≤h s) : d^2/2≤f (c+d)+f (c-d)-2*f c := by
  have pair {u : ℝ} (hu : u∈Icc 0 d) : u≤g (c+u)-g (c-u) := by
    let F := fun t=>g (c+t)-g (c-t)-t
    have de (t:ℝ) : HasDerivAt F (h (c+t)+h (c-t)-1) t := by
      convert! (((dg (c+t)).comp t ((hasDerivAt_id t).const_add c)).sub
        ((dg (c-t)).comp t ((hasDerivAt_id t).const_sub c))).sub (hasDerivAt_id t) using 1
      ring
    have H:=growing hu.1 de (fun t ht=>by
      have l:=bd (c+t) ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.2]⟩
      have r:=bd (c-t) ⟨by linarith [ht.2,hu.2],by linarith [ht.1,hu.2]⟩
      linarith)
    dsimp [F] at H
    simp only [add_zero,sub_zero,sub_self] at H
    linarith
  let F := fun t=>f (c+t)+f (c-t)-t^2/2
  have de (t:ℝ) : HasDerivAt F (g (c+t)-g (c-t)-t) t := by
    convert! (((df (c+t)).comp t ((hasDerivAt_id t).const_add c)).add
      ((df (c-t)).comp t ((hasDerivAt_id t).const_sub c))).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1
    simp only [id_eq]
    ring
  have H:=growing dd de (fun _ hu=>by linarith [pair hu])
  dsimp [F] at H
  simp only [add_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] at H
  linarith

/-- An actual curvature zero and three derivative bounds on its short window
control pitch independently of winding, period and covering. -/
theorem pitch_at_inflection {c D V G : ℝ} (hD : 0<D) (atZero : z.k c=0)
    (hv : ∀s∈Icc (c-1/(2*D)) (c+1/(2*D)),|z.v s|≤V)
    (hg : ∀s∈Icc (c-1/(2*D)) (c+1/(2*D)),|-(z.k s)^3/2-z.p s|≤G)
    (hq : ∀s∈Icc (c-1/(2*D)) (c+1/(2*D)),|z.v s*z.p s-z.k s^2*z.q s|≤D) :
    |b|≤32*V*D^2+8*G*D := by
  let d:=1/(2*D)
  have hd : 0<d := by dsimp [d];positivity
  have ad : D*d=1/2 := by dsimp [d];field_simp
  have hc : c∈Icc (c-d) (c+d) := ⟨by linarith,by linarith⟩
  have hl : c-d∈Icc (c-d) (c+d) := ⟨le_rfl,by linarith⟩
  have hr : c+d∈Icc (c-d) (c+d) := ⟨by linarith,le_rfl⟩
  let f:=fun t=>(z.p t^2+z.q t^2)/2
  have df (s:ℝ) : HasDerivAt f (z.q s) s := by
    convert! (((z.dp s).pow 2).add ((z.dq s).pow 2)).div_const 2 using 1
    ring
  have slope (s:ℝ) (hs : s∈Icc (c-d) (c+d)) : 1/2≤1+z.k s*z.p s := by
    have h:=lip (z.q_second_jet) hq hc hs
    rw [atZero,zero_mul,add_zero] at h
    have w : |s-c|≤d := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have B:=(abs_le.mp (h.trans (mul_le_mul_of_nonneg_left w hD.le))).1
    linarith
  let Δ:=f (c+d)+f (c-d)-2*f c
  have low : d^2/2≤Δ := symmetric_difference hd.le df z.dq slope
  have non : 0≤Δ := by linarith [sq_nonneg d]
  have a:=lip z.correctedRadius_hasDerivAt hg hc hl
  have r:=lip z.correctedRadius_hasDerivAt hg hc hr
  rw [show c-d-c= -d by ring,abs_neg,abs_of_pos hd] at a
  rw [show c+d-c=d by ring,abs_of_pos hd] at r
  have vl:=abs_le.mp (hv _ hl)
  have vc:=abs_le.mp (hv _ hc)
  have vr:=abs_le.mp (hv _ hr)
  have folded (s:ℝ) : z.correctedRadius s=b*f s+z.v s := by dsimp [correctedRadius,f];ring
  simp only [folded] at a r
  have cap : |b*Δ|≤2*G*d+4*V := by
    dsimp [Δ]
    exact abs_le.mpr ⟨by nlinarith [(abs_le.mp a).1,(abs_le.mp r).1],by nlinarith [(abs_le.mp a).2,(abs_le.mp r).2]⟩
  rw [abs_mul,abs_of_nonneg non] at cap
  have halt : |b| * (d^2/2)≤2*G*d+4*V := (mul_le_mul_of_nonneg_left low (abs_nonneg b)).trans cap
  dsimp [d] at halt
  field_simp [hD.ne'] at halt
  nlinarith

theorem pitch_of_support_bounds {c R M V : ℝ} (vnon : 0≤V)
    (nz : 0<R*(V+M^2)) (atZero : z.k c=0)
    (bounds : ∀s∈Icc (c-1/(2*(R*(V+M^2)))) (c+1/(2*(R*(V+M^2)))),
      |z.k s|≤M ∧ |z.v s|≤V ∧ |z.p s|≤R ∧ |z.q s|≤R) :
    |b|≤32*V*(R*(V+M^2))^2+8*(M^3/2+R)*(R*(V+M^2)) := by
  apply z.pitch_at_inflection nz atZero (fun s hs=>(bounds s hs).2.1)
  · intro s hs
    obtain ⟨hk,_,hp,_⟩:=bounds s hs
    calc
      _ ≤ |-(z.k s)^3/2| + |z.p s| := abs_sub _ _
      _ ≤ M^3/2+R := by
        rw [abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [pow_le_pow_left₀ (abs_nonneg _) hk 3]
  · intro s hs
    obtain ⟨hk,hv,hp,hq⟩:=bounds s hs
    calc
      _ ≤ |z.v s*z.p s| + |z.k s^2*z.q s| := abs_sub _ _
      _ ≤ V*R+M^2*R := by
        rw [abs_mul,abs_mul,abs_pow]
        exact add_le_add (mul_le_mul hv hp (abs_nonneg _) vnon)
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hk 2) hq (abs_nonneg _) (sq_nonneg M))
      _ = _ := by ring

#print axioms pitch_of_support_bounds
#print axioms q_third_jet
#print axioms pitch_at_inflection
end ClosedSimilarity.PeriodicSupportProfile
