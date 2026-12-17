import DBInsert
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
namespace Marks

def Positive (w : Weight) : Prop := ∀ x, (w x).im = 0 ∧ 0 ≤ (w x).re

def obs {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) (a : Sample) : ℝ :=
  (vertexProd s w a).re

def single (w : Weight) (a : Sample) : ℝ := (a.2 w).re

def mean {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) (ν : Law) :=
  ∫ a, obs s w a ∂ν

variable {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight)
  (v : Weight) (μ : Law)

theorem sign_insert (a : Sample) :
    obs s w a * single v a =
     (obs (Fin.cons true s) (Fin.cons v w) a + obs (Fin.cons false s) (Fin.cons v w) a) / 2 := by
  let z := vertexProd s w a
  have h (b : Bool) :
      vertexProd (Fin.cons b s) (Fin.cons v w) a = signed (a.2 v) b * z := by
    unfold z vertexProd
    rw [Fin.prod_univ_succ]
    simp
  unfold obs single
  rw [h,h]
  simp [signed, z, Complex.mul_re]
  ring

theorem insert_mean
    (ht : Integrable (obs (Fin.cons true s) (Fin.cons v w)) μ)
    (hf : Integrable (obs (Fin.cons false s) (Fin.cons v w)) μ) :
    Integrable (fun a => obs s w a * single v a) μ ∧
    (∫ a, obs s w a * single v a ∂μ) =
      (mean (Fin.cons true s) (Fin.cons v w) μ +
       mean (Fin.cons false s) (Fin.cons v w) μ) / 2 := by
  have he := funext (sign_insert s w v)
  rw [he]
  refine ⟨(ht.add hf).div_const 2, ?_⟩
  rw [integral_div, integral_add ht hf]
  rfl

/-- Increasing finite-volume quantities need only eventual nesting: this applies
also to translated boxes directed by clearance. -/
theorem eventually_increasing {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → ℝ)
    (h : ∀ᶠ i in l, ∀ᶠ j in l, f i ≤ f j)
    (hb : ∃ B, ∀ᶠ i in l, f i ≤ B) : ∃ a, Tendsto f l (𝓝 a) := by
  let S := {x : ℝ | ∀ᶠ j in l, x ≤ f j}
  obtain ⟨B,hB⟩ := hb
  have hs : BddAbove S := by
    refine ⟨B, fun x hx => ?_⟩
    obtain ⟨j,hj,hj'⟩ := ((show ∀ᶠ j in l, x ≤ f j from hx).and hB).exists
    exact hj.trans hj'
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := h.exists
    exact ⟨f i,hi⟩
  refine ⟨sSup S, tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨x,hx,hax⟩ := exists_lt_of_lt_csSup hn ha
    exact (show ∀ᶠ j in l, x ≤ f j from hx).mono fun _ hj => hax.trans_le hj
  · intro a ha
    exact h.mono fun i hi => (le_csSup hs (show f i ∈ S from hi)).trans_lt ha

structure Data (ν : Wall → Square → Law) : Prop where
  /-- Angular order on compact nonnegative probes. -/
  order : ∀ {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight), (∀ i, Positive (w i)) →
    ∀ᶠ q in Square.exhaust,
      (∀ b, mean s w (ν .N q) ≤ mean s w (ν b q) ∧
        mean s w (ν b q) ≤ mean s w (ν .D q)) ∧
      (∀ᶠ t in Square.exhaust, mean s w (ν .N q) ≤ mean s w (ν .N t) ∧
        mean s w (ν .D t) ≤ mean s w (ν .D q))
  /-- The local first-moment discrepancy vanishes. -/
  one : ∀ v : Weight, Positive v →
    Tendsto (fun q => (∫ a, single v a ∂ν .D q) - ∫ a, single v a ∂ν .N q)
      Square.exhaust (𝓝 0)
  moment : ∀ {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) (q : Square) (b : Wall),
    Integrable (vertexProd s w) (ν b q)
  /-- Invariance under global field negation, expressed on signed marks. -/
  real_mean : ∀ {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight), (∀ i, Positive (w i)) →
    ∀ q b, (∫ a, vertexProd s w a ∂ν b q) = (mean s w (ν b q) : ℂ)
  /-- Negative local activation perturbation keeps the two-copy comparison. -/
  insert : ∀ {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight), (∀ i, Positive (w i)) →
    ∀ v : Weight, Positive v → ∃ r b : ℝ, 0 < r ∧
      ∀ᶠ q in Square.exhaust, Insert.Bound (ν .D q) (ν .N q) (obs s w) (single v) r b

variable {ν : Wall → Square → Law}

theorem Data.bracket (hd : Data ν) (hw : ∀ i, Positive (w i)) :
    ∃ u t : ℝ, u ≤ t ∧
      Tendsto (fun q => mean s w (ν .N q)) Square.exhaust (𝓝 u) ∧
      Tendsto (fun q => mean s w (ν .D q)) Square.exhaust (𝓝 t) := by
  have h := hd.order s w hw
  obtain ⟨q,_,hq⟩ := h.exists
  have hne := h.mono (fun _ hh => (hh.1 Wall.D).1)
  obtain ⟨u, hu⟩ := eventually_increasing (fun q => mean s w (ν .N q))
    (h.mono (fun _ hh => hh.2.mono (fun _ ht => ht.1)))
    ⟨mean s w (ν .D q), (hq.and hne).mono (fun _ hq' => hq'.2.trans hq'.1.2)⟩
  obtain ⟨t, ht⟩ := eventually_increasing (fun q => -mean s w (ν .D q))
    (h.mono (fun _ hh => hh.2.mono (fun _ ht => neg_le_neg ht.2)))
    ⟨-mean s w (ν .N q), (hq.and hne).mono (fun _ hq' => neg_le_neg (hq'.1.1.trans hq'.2))⟩
  have ht' : Tendsto (fun q => mean s w (ν .D q)) Square.exhaust (𝓝 (-t)) := by
    simpa using ht.neg
  exact ⟨u,-t,le_of_tendsto_of_tendsto hu ht' hne,hu,ht'⟩

theorem Data.single_limit (hd : Data ν) (hv : Positive v) :
    ∃ x : ℝ, Tendsto (fun q => ∫ a, single v a ∂ν .D q) Square.exhaust (𝓝 x) ∧
             Tendsto (fun q => ∫ a, single v a ∂ν .N q) Square.exhaust (𝓝 x) := by
  obtain ⟨x,_,_,h,_⟩ := hd.bracket (fun _ : Fin 1 => true) (fun _ => v) (fun _ => hv)
  have hn : Tendsto (fun q => ∫ a, single v a ∂ν .N q) Square.exhaust (𝓝 x) := by
    simpa [mean, obs, vertexProd, single, signed] using h
  exact ⟨x, by simpa using (hd.one v hv).add hn, hn⟩

theorem Data.single_int (hd : Data ν) (q : Square) (b : Wall) :
    Integrable (single v) (ν b q) := by
  have h := hd.moment (fun _ : Fin 1 => true) (fun _ => v) q b
  unfold single
  simpa [vertexProd, signed] using h.re

theorem Data.obs_int (hd : Data ν) (q : Square) (b : Wall) :
    Integrable (obs s w) (ν b q) := (hd.moment s w q b).re

theorem Data.more (hd : Data ν) (b : Wall)
    {t f : ℝ}
    (ht : Tendsto (fun q => mean (Fin.cons true s) (Fin.cons v w) (ν b q))
      Square.exhaust (𝓝 t))
    (hf : Tendsto (fun q => mean (Fin.cons false s) (Fin.cons v w) (ν b q))
      Square.exhaust (𝓝 f)) :
    Tendsto (fun q => ∫ a, obs s w a * single v a ∂ν b q)
      Square.exhaust (𝓝 ((t + f) / 2)) := by
  apply Tendsto.congr' _ ((ht.add hf).div_const 2)
  exact Eventually.of_forall fun q =>
    (insert_mean s w v (ν b q) (hd.obs_int _ _ q b) (hd.obs_int _ _ q b)).2.symm

variable [∀ b q, IsProbabilityMeasure (ν b q)]

theorem Data.add_mark (hd : Data ν) (hw : ∀ i, Positive (w i)) (hv : Positive v)
    {a : ℝ} (hD : Tendsto (fun q => mean s w (ν .D q)) Square.exhaust (𝓝 a))
    (hN : Tendsto (fun q => mean s w (ν .N q)) Square.exhaust (𝓝 a)) (b : Bool) :
    ∃ u, Tendsto (fun q => mean (Fin.cons b s) (Fin.cons v w) (ν .D q)) Square.exhaust (𝓝 u) ∧
         Tendsto (fun q => mean (Fin.cons b s) (Fin.cons v w) (ν .N q)) Square.exhaust (𝓝 u) := by
  have hm : ∀ i, Positive ((Fin.cons v w : Fin (k+1) → Weight) i) := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hv
    | succ i => simpa using hw i
  obtain ⟨x,hxD,hxN⟩ := hd.single_limit v hv
  obtain ⟨nt,dt,hot,hnt,hdt⟩ := hd.bracket (Fin.cons true s) (Fin.cons v w) hm
  obtain ⟨nf,df,hof,hnf,hdf⟩ := hd.bracket (Fin.cons false s) (Fin.cons v w) hm
  obtain ⟨r,B,hr,hb⟩ := hd.insert s w hw v hv
  have hi (q : Square) (b' : Wall) :=
    (insert_mean s w v (ν b' q) (hd.obs_int _ _ q b') (hd.obs_int _ _ q b')).1
  have hle := Insert.insert_le (ν .D) (ν .N) hr hb
    (Eventually.of_forall fun q => ⟨hd.obs_int _ _ q _, hd.obs_int _ _ q _,
      hd.single_int _ q _, hd.single_int _ q _, hi q _, hi q _⟩)
    hD hN hxD hxN (hd.more s w v .D hdt hdf) (hd.more s w v .N hnt hnf)
  cases b
  · have e : df = nf := by linarith
    exact ⟨nf, e ▸ hdf, hnf⟩
  · have e : dt = nt := by linarith
    exact ⟨nt, e ▸ hdt, hnt⟩

theorem Data.coincide (hd : Data ν) (hw : ∀ i, Positive (w i)) :
    ∃ u, Tendsto (fun q => mean s w (ν .D q)) Square.exhaust (𝓝 u) ∧
         Tendsto (fun q => mean s w (ν .N q)) Square.exhaust (𝓝 u) := by
  induction k with
  | zero =>
    refine ⟨1, ?_, ?_⟩ <;> simp [mean, obs, vertexProd]
  | succ k ih =>
    obtain ⟨u,hD,hN⟩ := ih (Fin.tail s) (Fin.tail w) (fun i => hw i.succ)
    simpa only [Fin.cons_self_tail] using
      hd.add_mark (Fin.tail s) (Fin.tail w) (w 0) (fun i => hw i.succ) (hw 0) hD hN (s 0)

theorem Data.limit_pos (hd : Data ν) (hw : ∀ i, Positive (w i)) :
    ∃ z : ℂ, ∀ b : Wall,
      Tendsto (fun q => ∫ a, vertexProd s w a ∂ν b q) Square.exhaust (𝓝 z) := by
  obtain ⟨u,hD,hN⟩ := hd.coincide s w hw
  refine ⟨u, fun b => ?_⟩
  have h := (hd.order s w hw).mono (fun _ h => h.1 b)
  have hz := hN.squeeze' hD (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)
  apply Tendsto.congr' _ ((Complex.continuous_ofReal.tendsto _).comp hz)
  exact Eventually.of_forall fun q => (hd.real_mean s w hw q b).symm

end Marks
end Debye

