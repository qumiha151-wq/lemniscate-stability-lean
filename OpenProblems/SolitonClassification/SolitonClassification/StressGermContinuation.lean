import SolitonClassification.BoundaryRateRecognition

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

theorem agreement_closed {k : ℝ→ℝ} {a b L : ℝ} (hk : ContDiff ℝ ∞ k)
    (u : PeriodicSupportProfile a b L) (pos : 0<a) (non : ∃x y,u.k x≠u.k y)
    (W : ∀t,wronskian (firstColumn k) (deriv k) (curvatureLoad k) t=0) :
    IsClosed (agreement k u.k) := by
  apply isClosed_of_closure_subset
  intro s hs
  have hu:=(coordinates_smooth u).1
  have eqs (n : ℕ) := jets_on_germ_closure hs hk hu (fun _ hx=>hx) n
  have ex : ∃m, iteratedDeriv m k s≠0 := by
    by_contra! z
    have zz (n : ℕ) : JetSampling.sample u s n=0 := (eqs n).symm.trans (z n)
    have line:=JetSampling.constant_of_four_zero_jets u pos s (zz 0) (zz 1) (zz 2) (zz 3)
    obtain ⟨x,y,ne⟩:=non
    exact ne ((line x).trans (line y).symm)
  classical
  let m:=Nat.find ex
  have lead : iteratedDeriv m k s≠0 := Nat.find_spec ex
  have zero (j : ℕ) (hj : j<m) : iteratedDeriv j k s=0 := not_not.mp (Nat.find_min ex hj)
  let R:=profileSupportH u
  have hr : ContDiff ℝ ∞ R :=
    (contDiff_const.mul (coordinates_smooth u).2.2.2).sub (contDiff_const.mul (coordinates_smooth u).2.2.1)
  have flat (n : ℕ) : iteratedDeriv n (fun x=>numerator k b x-k x*R x) s=0 := by
    have ez (t : ℝ) (ht : t∈agreement k u.k) :
        (fun x=>numerator k b x-k x*R x)=ᶠ[𝓝 t] (fun _=>0) := by
      have ek : k=ᶠ[𝓝 t] u.k:=ht
      filter_upwards [ek,(force_congr ek).deriv] with y hy hF
      change deriv (force k) y+b-k y*R y=0
      rw [hF,hy]
      exact sub_eq_zero.mpr (numerator_eq_of_profile u y)
    have z:=jets_on_germ_closure hs ((numerator_smooth hk b).sub (hk.mul hr)) contDiff_const ez n
    simpa using z
  have rate:=boundary_rate_law hk u pos non W hs
  have nz:=finite_order_eventually_ne_zero k s m hk zero lead
  have off : ∀ᶠ y in 𝓝[≠] s,HasDerivAt (fun t=>numerator k b t/k t) (supportDerivative k a y) y := by
    filter_upwards [rate.filter_mono nhdsWithin_le_nhds,nz] with y hy hny
    exact quotient_derivative hk hy hny
  obtain ⟨H,value,num,dH⟩:=quotient_extension m (numerator_smooth hk b) hk hr
    (supportDerivative_smooth hk a).continuous.continuousAt (fun j _=>flat j) zero lead off
  have eqn : stress k H s=stress u.k R s := by
    have k0 : k s=u.k s := eqs 0
    have k1 : deriv k s=deriv u.k s := by simpa only [iteratedDeriv_one] using eqs 1
    have hF:=jets_on_germ_closure hs (force_smooth hk) (force_smooth hu)
      (fun x hx=>force_congr hx) 0
    funext i
    fin_cases i
    · exact k0
    · exact k1
    · exact hF
    · exact value
  have same:=stress_germ_unique (local_stress hk num dH) (physical_stress u) eqn
  exact same.mono (fun _ ht=>congrFun ht 0)

#print axioms agreement_closed
end ClosedSimilarity.IntrinsicRecognition
