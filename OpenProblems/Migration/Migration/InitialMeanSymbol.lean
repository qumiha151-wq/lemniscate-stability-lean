import Migration.InitialMeanFourier

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

def termSlope (k:ℕ) (c s:ℤ) (x:ℝ) : ℝ :=
  k*(-(c:ℝ)*Real.sin (k*x)+(s:ℝ)*Real.cos (k*x))

def seriesSlope (modes:List Mode) (x:ℝ) :=
  (modes.map fun (k,c,s)=>termSlope k c s x).sum

theorem series_deriv (modes:List Mode) (x:ℝ) : HasDerivAt (series modes) (seriesSlope modes x) x := by
  induction modes with
  | nil=>exact hasDerivAt_const x 0
  | cons m ms ih=>
    obtain ⟨k,c,s⟩:=m
    have h:= (hasDerivAt_id x).const_mul (k:ℝ)
    have d:=((h.cos.const_mul (c:ℝ)).add (h.sin.const_mul (s:ℝ))).add ih
    rw [show series ((k,c,s)::ms)=(fun y=>(c:ℝ)*Real.cos (k*y)+(s:ℝ)*Real.sin (k*y)+series ms y) from
      funext fun y=>by simp [series]]
    apply d.congr_deriv
    change _=termSlope k c s x+seriesSlope ms x
    apply congrArg (·+seriesSlope ms x)
    simp only [termSlope,id_eq]
    ring

theorem carrier_trig (k:ℤ) (x:ℝ) : carrier k x=
    ((Real.cos ((k:ℝ)*x):ℝ):ℂ)+((Real.sin ((k:ℝ)*x):ℝ):ℂ)*Complex.I := by
  rw [carrier,show (k:ℂ)*((x:ℂ)*Complex.I)=(((k:ℝ)*x:ℝ):ℂ)*Complex.I from by push_cast;ring,
    Complex.exp_mul_I]
  norm_cast

theorem symbol_term_value (k:ℕ) (hk:k≤500) (c s:ℤ) (x:ℝ) :
    carrier (-500) x*pairValue (symbolTerm k c s) x=2*Complex.I*(termSlope k c s x:ℂ) := by
  have pos:carrier (-500) x*carrier ((500+k:ℕ):ℤ) x=carrier (k:ℤ) x := by
    rw [←carrier_add];congr 1;omega
  have neg:carrier (-500) x*carrier ((500-k:ℕ):ℤ) x=carrier (-(k:ℤ)) x := by
    rw [←carrier_add];congr 1;omega
  simp only [symbolTerm,value_pairAdd,value_pairShift,mul_add,←mul_assoc,pos,neg]
  simp only [pairValue,value_scalar,carrier_trig,Int.cast_neg,Int.cast_natCast,neg_mul,Real.cos_neg,Real.sin_neg,
    termSlope]
  push_cast
  ring

theorem symbol_base_value (modes:List Mode) (band:∀m∈modes,m.1≤500) (x:ℝ) :
    carrier (-500) x*pairValue (baseSymbol modes) x=(2:ℂ)^69*Complex.I*(seriesSlope modes x:ℂ) := by
  induction modes with
  | nil=>simp [baseSymbol,seriesSlope]
  | cons m ms ih=>
    obtain ⟨k,c,s⟩:=m
    simp only [baseSymbol,value_pairAdd,mul_add,symbol_term_value k (band _ List.mem_cons_self),
      ih (fun m hm=>band m (List.mem_cons_of_mem _ hm)),seriesSlope,List.map_cons,List.sum_cons,termSlope]
    push_cast
    ring

/-- The computed Laurent polynomial is exactly the derivative of the actual
corrected angle in the integrating-factor equation, with denominator 2^115. -/
theorem symbol_is_angle (x:ℝ) : carrier (-500) x*pairValue (angleSymbol referenceModes) x=
    (2:ℂ)^115*Complex.I*((deriv initialAngle x:ℝ):ℂ) := by
  have band:∀m∈referenceModes,m.1≤500 := by
    have h:referenceModes.all (fun m=>decide (m.1≤500))=true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using h
  have n:HasDerivAt (fun y:ℝ=>24*y) 24 x:=by simpa using (hasDerivAt_id x).const_mul 24
  have d:=((((series_deriv referenceModes x).const_add 110290786044583).div_const 70368744177664).add
    ((Real.hasDerivAt_sin x).const_mul (113680087014457274194441/40564819207303340847894502572032))).add
    (n.cos.const_mul (69782410448738776397108433/10384593717069655257060992658440192))
  rw [show deriv initialAngle x=_ from d.deriv]
  unfold angleSymbol
  simp only [value_pairAdd,mul_add,symbol_base_value _ band,symbol_term_value 1 (by decide),
    symbol_term_value 24 (by decide),termSlope]
  push_cast
  ring

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.symbol_is_angle
