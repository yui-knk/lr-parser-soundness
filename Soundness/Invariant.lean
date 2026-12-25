import Soundness.Interpreter

variable {G : Grammar}

-- 文法上の導出関係

mutual
  inductive Derives : (x : G.Sym) → (w : List G.Terminal) → Prop where
    | terminal (t : G.Terminal) :
        Derives (Symbol.T t) [t]
    | nonterminal (p : G.ProductionId) (w : List G.Terminal)
        (h : DerivesList (G.prod p).rhsRev.reverse w) :
        Derives (Symbol.NT (G.prod p).lhs) w

  inductive DerivesList : (xs : List G.Sym) → (w : List G.Terminal) → Prop where
    | nil :
        DerivesList [] []
    | cons (x : G.Sym) (xs : List G.Sym) (u v : List G.Terminal)
        (hx : Derives x u) (hs : DerivesList xs v) :
        DerivesList (x :: xs) (u ++ v)
end

infix:50 " →* " => Derives
infix:50 " →* " => DerivesList

-- スタック上の導出関係

variable {A : Automaton G}

inductive StackDerives :
    (stack : List A.NonInitState) → (w : List G.Terminal) → Prop where
  | nil :
      StackDerives [] []
  | cons (stack : List A.NonInitState) (s : A.NonInitState)
      (u v : List G.Terminal)
      (hs : StackDerives stack u) (hx : A.incoming s →* v) :
      StackDerives (s :: stack) (u ++ v)

infix:50 " ⇒ " => StackDerives

-- Soundness不変条件

def Interpreter.SoundnessInvariant
    (self : Interpreter A) (input : List G.Terminal) : Prop :=
  ∃ w, self.stack ⇒ w ∧ input = w ++ self.input

---- 初期状態
theorem Interpreter.initial_invariant
    (A : Automaton G) (input : List G.Terminal) :
    ({ stack := [], input := input } : Interpreter A).SoundnessInvariant input :=
  ⟨[], StackDerives.nil (A := A), rfl⟩

---- shift
theorem Interpreter.shift_invariant
    (self : Interpreter A) (input : List G.Terminal)
    (t : G.Terminal) (rest : List G.Terminal) (s : A.NonInitState)
    (h : A.IncomingConsistent)
    (hinv : self.SoundnessInvariant input)
    (hrest : self.input = t :: rest)
    (hshift : A.actionTable self.currentState (some t) = Action.shift s) :
    ({ stack := s :: self.stack, input := rest } : Interpreter A).SoundnessInvariant input := by
  obtain ⟨w, hstack, hw⟩ := hinv

  have hincoming : A.incoming s = Symbol.T t :=
    h.1 self.currentState t s hshift

  have hx : A.incoming s →* [t] := by
    rw [hincoming]
    exact Derives.terminal t

  have hnext : (s :: self.stack) ⇒ (w ++ [t]) :=
    StackDerives.cons self.stack s w [t] hstack hx

  have hinput : input = (w ++ [t]) ++ rest := by
    -- ⊢ input = (w ++ [t]) ++ rest
    rw [hw]
    -- ⊢ w ++ self.input = (w ++ [t]) ++ rest
    rw [hrest]
    -- ⊢ w ++ (t :: rest) = (w ++ [t]) ++ rest
    rw [List.append_assoc]
    -- ⊢ w ++ (t :: rest) = w ++ ([t] ++ rest)
    rfl

  exact ⟨w ++ [t], hnext, hinput⟩

---- reduce
theorem DerivesList.snoc
    {xs : List G.Sym} {x : G.Sym} {u v : List G.Terminal}
    (hs : xs →* u) (hx : x →* v) :
    (xs ++ [x] →* (u ++ v)) := by
  induction xs generalizing u with
  | nil =>
      cases hs with
      | nil =>
          simpa using DerivesList.cons x [] v [] hx DerivesList.nil
  | cons y ys ih =>
      cases hs with
      | cons _ _ a b hy hys =>
          rw [List.append_assoc]
          exact DerivesList.cons y (ys ++ [x]) a (b ++ v) hy (ih hys)

variable [DecidableEq G.Sym]

theorem Interpreter.pop_invariant
    {self afterPop : Interpreter A}
    {symbols : List G.Sym} {w : List G.Terminal}
    (hstack : self.stack ⇒ w)
    (hpop : self.pop symbols = some afterPop) :
    afterPop.input = self.input ∧
    ∃ u v, w = u ++ v ∧ afterPop.stack ⇒ u ∧ symbols.reverse →* v := by
  induction symbols generalizing self w with
  | nil =>
      simp [Interpreter.pop] at hpop
      subst afterPop
      have hsplit : w = w ++ [] := by
        rw [List.append_nil]
      exact ⟨rfl, w, [], hsplit, hstack, DerivesList.nil⟩
  | cons x xs ih =>
      cases htop : self.stack with               -- (1)
      | nil => simp [Interpreter.pop, htop] at hpop
      | cons s rest =>
          by_cases hincoming : A.incoming s = x  -- (2)
          . simp [Interpreter.pop, htop, hincoming] at hpop
            rw [htop] at hstack
            cases hstack with
            | cons _ _ w' v'' hs hx =>
                rw [hincoming] at hx
                obtain ⟨hrest, u, v', hsplit, hu, hv⟩ := ih hs hpop
                refine ⟨hrest, u, v' ++ v'', ?_, hu, ?_⟩
                . rw [hsplit, List.append_assoc]
                . rw [List.reverse_cons]
                  exact DerivesList.snoc hv hx
          . simp [Interpreter.pop, htop, hincoming] at hpop

theorem Interpreter.reduceStep_invariant
    (self next : Interpreter A) (p : G.ProductionId)
    (input : List G.Terminal)
    (h : A.IncomingConsistent)
    (hinv : self.SoundnessInvariant input)
    (hreduce : self.reduceStep p = Interpreter.StepResult.progress next) :
    next.SoundnessInvariant input := by
  unfold Interpreter.reduceStep at hreduce
  cases hpop : self.pop (G.prod p).rhsRev with
  | none => simp [hpop] at hreduce
  | some afterPop =>
      cases hgoto : A.gotoTable afterPop.currentState (G.prod p).lhs with
      | none => simp [hpop, hgoto] at hreduce
      | some s =>
          simp [hpop, hgoto] at hreduce
          subst next

          obtain ⟨w, hstack, hw⟩ := hinv

          have hincoming : A.incoming s = Symbol.NT (G.prod p).lhs :=
            h.2 afterPop.currentState (G.prod p).lhs s hgoto

          obtain ⟨hrest, u, v, hsplit, hu, hv⟩ :=
            Interpreter.pop_invariant hstack hpop

          have hx : A.incoming s →* v := by
            rw [hincoming]
            exact Derives.nonterminal p v hv

          have hnext : (s :: afterPop.stack) ⇒ w := by
            rw [hsplit]
            exact StackDerives.cons afterPop.stack s u v hu hx

          have hinput : input = w ++ afterPop.input := by
            rw [hrest]
            exact hw

          exact ⟨w, hnext, hinput⟩

---- step
theorem Interpreter.step_invariant
    (self : Interpreter A) (input : List G.Terminal)
    (h : A.IncomingConsistent)
    (hinv : self.SoundnessInvariant input) :
    match self.step with
    | Interpreter.StepResult.progress next => next.SoundnessInvariant input
    | Interpreter.StepResult.accept => Symbol.NT A.startSymbol →* input
    | Interpreter.StepResult.fail => True
    | Interpreter.StepResult.error => True := by
  unfold Interpreter.step
  cases haction : A.actionTable self.currentState self.input.head? with
  | shift s =>
      cases hrest : self.input with
      | nil => trivial
      | cons t rest =>
          rw [hrest] at haction
          exact Interpreter.shift_invariant self input t rest s h hinv hrest haction
  | reduce p =>
      dsimp
      cases hreduce : self.reduceStep p with
      | progress next =>
          exact Interpreter.reduceStep_invariant self next p input h hinv hreduce
      | accept =>
          simp [Interpreter.reduceStep] at hreduce
          split at hreduce
          . contradiction
          . split at hreduce
            . contradiction
            . contradiction
      | fail => trivial
      | error => trivial
  | accept =>
      cases hstack : self.stack with
      | nil => trivial
      | cons s tail =>
          cases tail with
          | cons => trivial
          | nil =>
              by_cases hincoming : A.incoming s = Symbol.NT A.startSymbol
              . by_cases hempty : self.input.isEmpty
                . simp [hincoming, hempty]
                  obtain ⟨w, hs, hw⟩ := hinv
                  rw [hstack] at hs
                  cases hs with
                  | cons _ _ u v hnil hx =>
                      cases hnil
                      simp at hempty
                      rw [hempty] at hw
                      simp at hw
                      rw [hincoming, ← hw] at hx
                      exact hx
                . simp [hincoming, hempty]
              . simp [hincoming]
  | fail => trivial
