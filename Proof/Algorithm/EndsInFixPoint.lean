import Proof.Algorithm.Definition

namespace Algorithm

open Proof (Program GlobName Expr)

theorem fixpoint_is_stable {c : Config} {G : GlobName} {L : Program}
    {hL : L.WellFormed} (hC : Solve.Star L (Config.start L hL) c)
    (h : InFixPoint c.fixpoints G)
    : Stable L c.fixpoints G (c.fixpoints.lookup G h) := by

  sorry

def FilteredProgram (L : Program) (F : FixPoints) : Program :=
  L.filter (fun d => match d with
  | .cls _ => true
  | .obj o => decide (InFixPoint F o.name))

theorem insertion_maintains_stability {c : Config} {G G' : GlobName} {L : Program}
    {hL : L.WellFormed} {σ : State G} {σ' : State G'} {F : FixPoints}
    (hC : Solve.Star L (Config.start L hL) c) (hfix : F = c.fixpoints)
    (hF: Proof.FixPoint F.glue (FilteredProgram L F)) (hS : Stable L F G σ)
    (hG' : (F.insert G σ) G' = σ')
    : Stable L (F.insert G σ) G' σ' := by
  by_cases heq : G = G'
  · refine ⟨?_, ?_⟩
    · intro σ₀ hgrow
      subst heq

      sorry
    · sorry
  · sorry

theorem stable_to_local_fixpoint {L : Program} {F : FixPoints}
    {G : GlobName} {σ : State G} (h : Stable L F G σ) :
    FixPoint G σ L F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ e₂ K₁ K₂ hobj hc₁ hc₂
    have hs := (h.1 _ (Grow.rmInit hobj hc₁ hc₂)).rm
    simpa [State.addRM] using hs
  · intro C body K hC hbody hc
    have hs := (h.1 _ (Grow.rmClosed hC hbody hc)).rm
    simpa [State.addRM] using hs
  · intro C e K Dp hC he hK
    have hs := (h.1 _ (Grow.retInit hC he hK)).ret C
    simpa [State.addRet] using hs
  · intro e₁ e₂ K₁ Dp hobj hK
    have hs := (h.1 _ (Grow.gfldOne hobj hK)).gfld₁
    simpa [State.GFld] using hs
  · intro e₁ e₂ K₂ Dp hobj hK
    have hs := (h.1 _ (Grow.gfldTwo hobj hK)).gfld₂
    simpa [State.GFld] using hs
  · intro c D e₁ e₂ K₁ K₂ Dp₁ Dp₂ hre hk₁ hk₂
    have hs := h.1 _ (Grow.fld hre hk₁ hk₂)
    constructor
    · simpa [State.addFldAt, State.Fld] using hs.fld₁ D
    · simpa [State.addFldAt, State.Fld] using hs.fld₂ D
  · intro c e₁ e₂ K₁ K₂ Dp₁ Dp₂ hre hk₁ hk₂ D hD
    have hs := (h.1 _ (Grow.param hre hk₁ hk₂)).param D
    change (σ.Param D ∪ ⋃ (_ : D ∈ Proof.classes K₁), K₂) ⊆ σ.Param D at hs
    intro p hp
    exact hs (Or.inr (Set.mem_iUnion.mpr ⟨hD, hp⟩))
  · intro G₀ c K₁ Dp₁ e₁ e₂ hre hk hG₀ D hD
    subst G₀
    have hs := (h.1 _ (Grow.thisG hre hk)).this D
    change (σ.This D ∪ ⋃ (_ : D ∈ Proof.classes K₁), Proof.objects K₁) ⊆ σ.This D at hs
    intro G' hG'
    exact hs (Or.inr (Set.mem_iUnion.mpr ⟨hD, hG'⟩))

private theorem hasObject_mem_globNames {L : Program} {G e₁ e₂}
    (hObj : L.HasObject G e₁ e₂) : G ∈ L.GlobNames := by
  induction L with
  | nil => simp [Program.HasObject] at hObj
  | cons d ds ih =>
    cases d with
    | cls cl =>
      simp [Program.HasObject, Program.GlobNames] at hObj ⊢
      exact ih hObj
    | obj ob =>
      simp [Program.HasObject, Program.GlobNames] at hObj ⊢
      rcases hObj with hObj | hObj
      · cases hObj
        simp
      · exact Or.inr (ih hObj)

theorem FilteredProgram.sub {L L' : Program} {F : FixPoints}
    (hF : L' = FilteredProgram L F)
    : ∀ d, d ∈ L' → d ∈ L := by
  subst L'
  intro d hd
  exact (List.mem_filter.mp hd).1

theorem FilteredProgram.object {L L' : Program} {G : GlobName}
    {F : FixPoints} (hF : L' = FilteredProgram L F) (hG : G ∈ L'.GlobNames)
    : InFixPoint F G := by
  subst L'
  induction L with
  | nil => simp [FilteredProgram, Program.GlobNames] at hG
  | cons d ds ih =>
    cases d with
    | cls cl =>
      exact ih (by simpa [FilteredProgram, Program.GlobNames] using hG)
    | obj ob =>
      by_cases h : InFixPoint F ob.name
      · simp [FilteredProgram, Program.GlobNames, h] at hG
        rcases hG with rfl | hG
        · exact h
        · exact ih hG
      · exact ih (by simpa [FilteredProgram, Program.GlobNames, h] using hG)

/-- Read the glued snapshot `F'` using local state `σ` and dependencies from `F`.
The snapshot contains `σ` and preserves all entries of `F`; `G` need not be in `F`.
Projection owners must be local or already solved in `F`. -/
theorem kj0_glue_bridge {G : GlobName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e : Expr} {K : Set Proof.OPair}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L none (Expr.proj e i) →
      Proof.KJ0 G F'.glue e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L none e) (h : Proof.KJ0 G F'.glue e K) :
    ∃ D, KJ0 σ F e K D := by
  revert hre
  induction h with
  | @proj e i K hk ih =>
    intro hre
    obtain ⟨D, hk'⟩ := ih (RE.proj hre)
    have hK := howners hre hk
    have hfields :
        (⋃ p, ⋃ hp : p ∈ K,
          if hG : p.1 = G then σ.Fld i p.2
          else (F.lookup p.1 ((hK p hp).resolve_left hG)).Fld i p.2) =
        ⋃ p ∈ K, F'.glue.Fld i p.1 p.2 := by
      apply Set.iUnion_congr
      intro p
      apply Set.iUnion_congr
      intro hp
      split
      · next heq => rw [heq, FixPoints.glue_fld hσ]
      · next hne =>
          obtain ⟨τ, hτ⟩ := (hK p hp).resolve_left hne
          rw [FixPoints.glue_fld (hF _ _ hτ), FixPoint.lookup_eq _ hτ]
    exact ⟨_, hfields ▸ KJ0.proj hK hk'⟩
  | @gproj H i =>
    intro hre
    have hin : InFixPoint F H := by
      by_contra hnot
      exact hst.2 none i H hre (Needs.gproj hnot)
    obtain ⟨τ, hτ⟩ := hin
    refine ⟨{H}, ?_⟩
    simpa only [FixPoints.glue_gfld (hF _ _ hτ), FixPoint.lookup_eq _ hτ] using
      (KJ0.gproj (σ := σ) (F := F) (i := i) ⟨τ, hτ⟩)
  | newC =>
    intro _
    exact ⟨_, KJ0.newC⟩
  | app _ ih =>
    intro hre
    obtain ⟨D, hk⟩ := ih (RE.app₁ hre)
    exact ⟨D, by simpa only [FixPoints.glue_ret hσ] using KJ0.app hk⟩
  | val =>
    intro _
    exact ⟨_, KJ0.val⟩

/-- Read a class body in the glued snapshot using its local state and solved dependencies. -/
theorem kj_glue_bridge {G : GlobName} {C : Proof.ClassName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e : Expr} {K : Set Proof.OPair}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L (some C) (Expr.proj e i) →
      Proof.KJ G C F'.glue e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L (some C) e) (h : Proof.KJ G C F'.glue e K) :
    ∃ D, KJ C σ F e K D := by
  revert hre
  induction h with
  | thisE =>
    intro _
    exact ⟨_, by simpa only [FixPoints.glue_this hσ] using (KJ.thisE (C := C))⟩
  | paramE =>
    intro _
    exact ⟨_, by simpa only [FixPoints.glue_param hσ] using (KJ.paramE (C := C))⟩
  | @proj e i K hk ih =>
    intro hre
    obtain ⟨D, hk'⟩ := ih (RE.proj hre)
    have hK := howners hre hk
    have hfields :
        (⋃ p, ⋃ hp : p ∈ K,
          if hG : p.1 = G then σ.Fld i p.2
          else (F.lookup p.1 ((hK p hp).resolve_left hG)).Fld i p.2) =
        ⋃ p ∈ K, F'.glue.Fld i p.1 p.2 := by
      apply Set.iUnion_congr
      intro p
      apply Set.iUnion_congr
      intro hp
      split
      · next heq => rw [heq, FixPoints.glue_fld hσ]
      · next hne =>
          obtain ⟨τ, hτ⟩ := (hK p hp).resolve_left hne
          rw [FixPoints.glue_fld (hF _ _ hτ), FixPoint.lookup_eq _ hτ]
    exact ⟨_, hfields ▸ KJ.proj hK hk'⟩
  | @gproj H i =>
    intro hre
    have hin : InFixPoint F H := by
      by_contra hnot
      exact hst.2 (some C) i H hre (Needs.gproj hnot)
    obtain ⟨τ, hτ⟩ := hin
    refine ⟨{H}, ?_⟩
    simpa only [FixPoints.glue_gfld (hF _ _ hτ), FixPoint.lookup_eq _ hτ] using
      (KJ.gproj (C := C) (σ := σ) (F := F) (i := i) ⟨τ, hτ⟩)
  | newC =>
    intro _
    exact ⟨_, KJ.newC⟩
  | app _ ih =>
    intro hre
    obtain ⟨D, hk⟩ := ih (RE.app₁ hre)
    exact ⟨_, by simpa only [FixPoints.glue_ret hσ] using KJ.app hk⟩
  | val =>
    intro _
    exact ⟨_, KJ.val⟩

/-- Translate calls in `F'.glue` back to the environment `F` used for stability. -/
theorem calls0_glue_bridge {G : GlobName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e₁ : Expr}
    {K₁: Set Proof.ClassName} (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L none (Expr.proj e i) →
      Proof.KJ0 G F'.glue e K →
      ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L none e₁)
    (h : Proof.Calls0 G F'.glue e₁ K₁)
    : Calls0 σ F e₁ K₁ := by
  revert hre
  induction h with
  | gproj =>
    intro _
    exact Calls0.gproj
  | proj _ ih =>
    intro hre
    exact Calls0.proj (ih (RE.proj hre))
  | newC _ _ ih₁ ih₂ =>
    intro hre
    exact Calls0.newC (ih₁ (RE.newC₁ hre)) (ih₂ (RE.newC₂ hre))
  | app hk _ _ ih₁ ih₂ =>
    intro hre
    obtain ⟨D, hk'⟩ := kj0_glue_bridge hσ hF hst howners (RE.app₁ hre) hk
    exact Calls0.app hk' (ih₁ (RE.app₁ hre)) (ih₂ (RE.app₂ hre))
  | val =>
    intro _
    exact Calls0.val

/-- Translate class-body calls back to the environment used for stability. -/
theorem calls_glue_bridge {G : GlobName} {C : Proof.ClassName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e : Expr} {K : Set Proof.ClassName}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L (some C) (Expr.proj e i) →
      Proof.KJ G C F'.glue e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L (some C) e) (h : Proof.Calls G C F'.glue e K) :
    Calls C σ F e K := by
  revert hre
  induction h with
  | thisE =>
    intro _
    exact Calls.thisE
  | paramE =>
    intro _
    exact Calls.paramE
  | gproj =>
    intro _
    exact Calls.gproj
  | proj _ ih =>
    intro hre
    exact Calls.proj (ih (RE.proj hre))
  | newC _ _ ih₁ ih₂ =>
    intro hre
    exact Calls.newC (ih₁ (RE.newC₁ hre)) (ih₂ (RE.newC₂ hre))
  | app hk _ _ ih₁ ih₂ =>
    intro hre
    obtain ⟨D, hk'⟩ := kj_glue_bridge hσ hF hst howners (RE.app₁ hre) hk
    exact Calls.app hk' (ih₁ (RE.app₁ hre)) (ih₂ (RE.app₂ hre))
  | val =>
    intro _
    exact Calls.val

/-- Bridge expression judgments in either an initializer or a class body. -/
theorem kjc_glue_bridge {G : GlobName} {σ : State G}
    {F F' : FixPoints} {L : Program} {c : Ctx} {e : Expr} {K : Set Proof.OPair}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {c e i K}, RE G σ L c (Expr.proj e i) →
      Proof.KJC G F'.glue c e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L c e) (h : Proof.KJC G F'.glue c e K) :
    ∃ D, KJC σ F c e K D := by
  cases c with
  | none => exact kj0_glue_bridge hσ hF hst (fun hre hk => howners hre hk) hre h
  | some C => exact kj_glue_bridge hσ hF hst (fun hre hk => howners hre hk) hre h

/-- Reachability in a glued state restricts to its local state in the full program. -/
theorem re_glue_bridge {G : GlobName} {σ : State G} {F : FixPoints}
    {L L' : Program} {c : Ctx} {e : Expr} (hσ : F G = some σ)
    (hL : ∀ d, d ∈ L' → d ∈ L) (h : Proof.RE F.glue L' G c e) :
    RE G σ L c e := by
  induction h with
  | init₁ hObj => exact RE.init₁ (hL _ hObj)
  | init₂ hObj => exact RE.init₂ (hL _ hObj)
  | body hRM hbody =>
    exact RE.body (by simpa only [FixPoints.glue_rm hσ] using hRM) (hL _ hbody)
  | proj _ ih => exact RE.proj ih
  | newC₁ _ ih => exact RE.newC₁ ih
  | newC₂ _ ih => exact RE.newC₂ ih
  | app₁ _ ih => exact RE.app₁ ih
  | app₂ _ ih => exact RE.app₂ ih

private theorem inFixPoint_of_glue_rm {F : FixPoints} {G : GlobName}
    {C : Proof.ClassName} (h : C ∈ F.glue.RM G) : InFixPoint F G := by
  cases hF : F G with
  | none => simp [FixPoints.glue, hF] at h
  | some σ => exact ⟨σ, hF⟩

theorem FilteredProgram.re_inFixPoint {F : FixPoints} {L : Program}
    {G : GlobName} {c : Ctx} {e : Expr}
    (h : Proof.RE F.glue (FilteredProgram L F) G c e) : InFixPoint F G := by
  induction h with
  | init₁ hObj => exact FilteredProgram.object rfl (hasObject_mem_globNames hObj)
  | init₂ hObj => exact FilteredProgram.object rfl (hasObject_mem_globNames hObj)
  | body hRM _ => exact inFixPoint_of_glue_rm hRM
  | proj _ ih => exact ih
  | newC₁ _ ih => exact ih
  | newC₂ _ ih => exact ih
  | app₁ _ ih => exact ih
  | app₂ _ ih => exact ih

theorem algo_fixpoint_is_decl_fixpoint {c : Config}
    {L L' : Program} {hL : L.WellFormed}
    (hC : Solve.Star L (Config.start L hL) c)
    (hF : L' = FilteredProgram L c.fixpoints)
    : Proof.FixPoint c.fixpoints.glue L' := by
  have empty_fixpoint {L' : Program} (hEmpty : ∀ G, G ∉ L'.GlobNames) :
      Proof.FixPoint (FixPoints.glue (fun _ => none)) L' := by
    have hNoObj : ∀ {G e₁ e₂}, ¬ L'.HasObject G e₁ e₂ := by
      intro G e₁ e₂ hObj
      exact hEmpty G (hasObject_mem_globNames hObj)
    have hNoRE : ∀ {G c e}, ¬ Proof.RE (FixPoints.glue (fun _ => none)) L' G c e := by
      intro G c e hRE
      induction hRE with
      | init₁ hObj => exact hNoObj hObj
      | init₂ hObj => exact hNoObj hObj
      | body hRM _ => simp [FixPoints.glue] at hRM
      | proj _ ih => exact ih
      | newC₁ _ ih => exact ih
      | newC₂ _ ih => exact ih
      | app₁ _ ih => exact ih
      | app₂ _ ih => exact ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro G e₁ e₂ K₁ K₂ hObj _ _
      exact (hNoObj hObj).elim
    · intro G C body K hRM _ _
      simp [FixPoints.glue] at hRM
    · intro G C e K hRM _ _
      simp [FixPoints.glue] at hRM
    · intro G e₁ e₂ K₁ hObj _
      exact (hNoObj hObj).elim
    · intro G e₁ e₂ K₂ hObj _
      exact (hNoObj hObj).elim
    · intro G c D e₁ e₂ K₁ K₂ hRE _ _
      exact (hNoRE hRE).elim
    · intro G c e₁ e₂ K₁ K₂ hRE _ _
      exact (hNoRE hRE).elim
    · intro G G₀ c K₁ e₁ e₂ hRE _ _
      exact (hNoRE hRE).elim
  induction hC generalizing L' with
  | refl =>
    apply empty_fixpoint
    intro G hG
    have h := FilteredProgram.object hF hG
    simp [Config.start, Config.fixpoints, InFixPoint] at h
  | tail hr hgrow ih =>
    induction hgrow with
    | step => exact ih hF
    | suspend => exact ih hF
    | cycle =>
      apply empty_fixpoint
      intro G hG
      have h := FilteredProgram.object hF hG
      simp [Config.fixpoints, InFixPoint] at h
    | @resume G₀ G₁ σ₀ σ₁ F S Q hst =>
      subst L'
      have hOld := ih rfl
      have hFresh : ¬ InFixPoint F G₀ := (config_wellformed hr).2.1
      have hPreserved : ∀ H (τ : State H),
          F H = some τ → (F.insert G₀ σ₀) H = some τ := by
        intro H τ hτ
        have hne : H ≠ G₀ := by
          rintro rfl
          exact hFresh ⟨τ, hτ⟩
        rw [FixPoints.insert_other hne]
        exact hτ
      -- Both the newly solved object and the old entries are stable over `F`.
      have hStable {G : GlobName} {σ : State G}
          (hσ : (F.insert G₀ σ₀) G = some σ) : Stable L F G σ := by
        by_cases heq : G = G₀
        · subst G
          have heqσ : σ₀ = σ := Option.some.inj (FixPoints.insert_self.symm.trans hσ)
          subst σ
          exact hst
        · have hσF : F G = some σ := by
            simpa only [FixPoints.insert_other heq] using hσ
          have hs := fixpoint_is_stable hr (show InFixPoint F G from ⟨σ, hσF⟩)
          simpa only [Config.fixpoints, FixPoint.lookup_eq _ hσF] using hs
      -- Remaining reachable-state invariant: projection owners are local or
      -- already solved in `F`. `Stable` only excludes unresolved global projections.
      have howners : ∀ {G : GlobName} {σ : State G},
          (F.insert G₀ σ₀) G = some σ →
          ∀ {c e i K}, RE G σ L c (Expr.proj e i) →
          Proof.KJC G (F.insert G₀ σ₀).glue c e K →
          ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1 := by
        intro G σ hσ c e i K hre hK p hp
        by_cases hlocal : p.1 = G
        · exact Or.inl hlocal
        · apply Or.inr
          have hneeds := (hStable hσ).2 c i p.1 sorry --hre
          have hSolved : InFixPoint F p.1 := by
            by_contra hnot
            exact hneeds (Needs.gproj hnot)
          exact hSolved
      simp [Config.fixpoints]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro G e₁ e₂ K₁ K₂ hObj hC₁ hC₂
        obtain ⟨σ, hσ⟩ := FilteredProgram.object rfl (hasObject_mem_globNames hObj)
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        have hObjL : Program.HasObject L G e₁ e₂ := FilteredProgram.sub rfl _ hObj
        have hCalls₁ : Calls0 σ F e₁ K₁ :=
          calls0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
            (RE.init₁ hObjL) hC₁
        have hCalls₂ : Calls0 σ F e₂ K₂ :=
          calls0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
            (RE.init₂ hObjL) hC₂
        simpa only [FixPoints.glue_rm hσ] using hLocalFix.rm_init hObjL hCalls₁ hCalls₂
      · intro G C body K hRM hclass hC
        obtain ⟨σ, hσ⟩ := inFixPoint_of_glue_rm hRM
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        rw [FixPoints.glue_rm hσ] at hRM ⊢
        have hclassL : Program.HasClass L C body := FilteredProgram.sub rfl _ hclass
        have hCalls : Calls C σ F body K :=
          calls_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
            (RE.body hRM hclassL) hC
        exact hLocalFix.rm_closed hRM hclassL hCalls
      · intro G C e K hRM hclass hK
        obtain ⟨σ, hσ⟩ := inFixPoint_of_glue_rm hRM
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        rw [FixPoints.glue_rm hσ] at hRM
        rw [FixPoints.glue_ret hσ]
        have hclassL : Program.HasClass L C e := FilteredProgram.sub rfl _ hclass
        obtain ⟨Dp, hK'⟩ :=
          kj_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
            (RE.body hRM hclassL) hK
        exact hLocalFix.ret_init hRM hclassL hK'
      · intro G e₁ e₂ K₁ hObj hK
        obtain ⟨σ, hσ⟩ := FilteredProgram.object rfl (hasObject_mem_globNames hObj)
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        have hObjL : Program.HasObject L G e₁ e₂ := FilteredProgram.sub rfl _ hObj
        obtain ⟨Dp, hK'⟩ :=
          kj0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
            (RE.init₁ hObjL) hK
        simpa only [FixPoints.glue_gfld hσ] using hLocalFix.gfld_init_one hObjL hK'
      · intro G e₁ e₂ K₂ hObj hK
        obtain ⟨σ, hσ⟩ := FilteredProgram.object rfl (hasObject_mem_globNames hObj)
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        have hObjL : Program.HasObject L G e₁ e₂ := FilteredProgram.sub rfl _ hObj
        obtain ⟨Dp, hK'⟩ :=
          kj0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
            (RE.init₂ hObjL) hK
        simpa only [FixPoints.glue_gfld hσ] using hLocalFix.gfld_init_two hObjL hK'
      · intro G c D e₁ e₂ K₁ K₂ hRE hK₁ hK₂
        obtain ⟨σ, hσ⟩ := FilteredProgram.re_inFixPoint hRE
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        have hre : RE G σ L c (Expr.newC D e₁ e₂) :=
          re_glue_bridge hσ (FilteredProgram.sub rfl) hRE
        obtain ⟨Dp₁, hK₁'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.newC₁ hre) hK₁
        obtain ⟨Dp₂, hK₂'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.newC₂ hre) hK₂
        simpa only [FixPoints.glue_fld hσ] using hLocalFix.fld_re hre hK₁' hK₂'
      · intro G c e₁ e₂ K₁ K₂ hRE hK₁ hK₂
        obtain ⟨σ, hσ⟩ := FilteredProgram.re_inFixPoint hRE
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        have hre : RE G σ L c (Expr.app e₁ e₂) :=
          re_glue_bridge hσ (FilteredProgram.sub rfl) hRE
        obtain ⟨Dp₁, hK₁'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.app₁ hre) hK₁
        obtain ⟨Dp₂, hK₂'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.app₂ hre) hK₂
        simpa only [FixPoints.glue_param hσ] using hLocalFix.param_re hre hK₁' hK₂'
      · intro G Gs c K₁ e₁ e₂ hRE hK hGs
        obtain ⟨σ, hσ⟩ := FilteredProgram.re_inFixPoint hRE
        have hSt := hStable hσ
        have hLocalFix := stable_to_local_fixpoint hSt
        have hre : RE G σ L c (Expr.app e₁ e₂) :=
          re_glue_bridge hσ (FilteredProgram.sub rfl) hRE
        obtain ⟨Dp, hK'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.app₁ hre) hK
        simpa only [FixPoints.glue_this hσ] using hLocalFix.this_re hre hK' hGs
    | @next G₀ G₁ σ₀ F Q hst hnF =>
        sorry
    | @finish G₀ σ₀ F hst => sorry

theorem solve_done_fixpoint {L : Program} {F : FixPoints} {hL : L.WellFormed}
    (h : Solve.Star L (Config.start L hL) (.done F)) : Proof.FixPoint F.glue L := by
  have hremove (Q : Queue) (G H : GlobName) (hH : H ∈ Q) :
      H = G ∨ H ∈ Q.remove G := by
    induction Q with
    | nil => simp at hH
    | cons g gs ih =>
      by_cases hg : g = G
      · subst g
        simpa [Queue.remove] using hH
      · simp only [List.mem_cons] at hH
        rcases hH with rfl | hH
        · exact Or.inr (by simp [Queue.remove, hg])
        · rcases ih hH with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (by simp [Queue.remove, hg, hmem])
  -- Every program object remains current, suspended, queued, or solved.
  have hcovered {c : Config} (hc : Solve.Star L (Config.start L hL) c) :
      match c with
      | .mk G _ F S Q => ∀ H ∈ L.GlobNames,
          H = G ∨ H ∈ S.globs ∨ H ∈ Q ∨ InFixPoint F H
      | .done F => ∀ H ∈ L.GlobNames, InFixPoint F H
      | .cycle _ => True := by
    induction hc with
    | refl =>
      intro H hH
      rcases List.exists_cons_of_ne_nil hL.1 with ⟨G, Q, hnames⟩
      simpa [Config.start, hnames, Stack.globs, InFixPoint] using hH
    | tail _ hstep ih =>
      cases hstep with
      | step => exact ih
      | suspend =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · exact Or.inr (Or.inl (by simp [Stack.globs, hcur]))
        · exact Or.inr (Or.inl (by simpa [Stack.globs] using Or.inr hstack))
        · rcases hremove _ _ _ hqueue with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Or.inr (Or.inl hmem))
        · exact Or.inr (Or.inr (Or.inr hfix))
      | cycle => trivial
      | resume =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · subst H
          exact Or.inr (Or.inr (Or.inr InFixPoint.insert))
        · simp only [Stack.globs, List.map_cons, List.mem_cons] at hstack
          rcases hstack with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Or.inl hmem)
        · exact Or.inr (Or.inr (Or.inl hqueue))
        · exact Or.inr (Or.inr (Or.inr hfix.mono_insert))
      | next =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · subst H
          exact Or.inr (Or.inr (Or.inr InFixPoint.insert))
        · simp [Stack.globs] at hstack
        · rcases List.mem_cons.mp hqueue with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Or.inr (Or.inl hmem))
        · exact Or.inr (Or.inr (Or.inr hfix.mono_insert))
      | finish =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · subst H
          exact InFixPoint.insert
        · simp [Stack.globs] at hstack
        · simp at hqueue
        · exact hfix.mono_insert
  have hFil : L = FilteredProgram L F := by
    symm
    apply List.filter_eq_self.mpr
    intro d hd
    cases d with
    | cls cl => rfl
    | obj ob =>
      exact decide_eq_true (hcovered h ob.name
        (hasObject_mem_globNames (show L.HasObject ob.name ob.init₁ ob.init₂ from hd)))
  exact algo_fixpoint_is_decl_fixpoint h hFil

end Algorithm
