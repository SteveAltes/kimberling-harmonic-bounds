(* One-step bounds for the two harmonic errors.
   Real arguments here and in subsequent files use Coq's standard reals.
   The four polynomial inputs are inverse indices, not the indices. *)
From Coq Require Export Reals Psatz Lia ZArith.
From Coquelicot Require Export Coquelicot.
Open Scope R_scope.

Definition plo (x : R) := x/2 - x^2/12.
Definition phi4 (x : R) := plo x + x^4/120.
Definition tri_hi (x : R) := x/6 - x^2/30 + 4*x^3/315.
Definition tri_lo (x : R) := tri_hi x - x^4/105.
Definition ord_drop (x : R) := ln (1+x) - x/(1+x).
Definition tri_drop (x : R) := (ln (1+x) - ln (1-x))/2 - x.
Definition ord_res (p : R -> R) (x : R) :=
  p x - p (x/(1+x)) - ord_drop x.
Definition tri_res (p : R -> R) (x : R) :=
  p (x^2/(1-x)) - p (x^2/(1+x)) - tri_drop x.

Lemma positive_step (f df : R -> R) (s : R) (hs : 0 < s) :
  f 0 = 0 ->
  (forall x, 0 <= x <= s -> is_derive f x (df x)) ->
  (forall x, 0 < x < s -> 0 < df x) -> 0 < f s.
Proof.
  intros f0 hd hp.
  destruct (MVT_cor2 f df 0 s hs
    (fun x hx => proj1 (is_derive_Reals f x (df x)) (hd x hx)))
    as [x [he hx]].
  pose proof (Rmult_lt_0_compat _ _ (hp x hx) hs) as h.
  lra.
Qed.

Ltac zero_step :=
  unfold ord_res,tri_res,ord_drop,tri_drop,tri_lo,tri_hi,phi4,plo;
  rewrite ?Rplus_0_r, ?Rminus_0_r, ?ln_1; field.
Ltac diff_step :=
  intros x hx; unfold ord_res,tri_res,ord_drop,tri_drop,tri_lo,tri_hi,phi4,plo;
  auto_derive; [repeat split; lra | field; repeat split; nra].

Lemma ord_lower_step (s : R) (hs : 0 < s) :
  plo s - plo (s/(1+s)) < ord_drop s.
Proof.
  assert (K : 0 < - ord_res plo s).
  { apply (positive_step (fun x => - ord_res plo x)
          (fun x => x^4/(6*(1+x)^3)) s hs).
    - zero_step.
    - diff_step.
    - intros x hx. apply Rdiv_lt_0_compat.
      + apply pow_lt. lra.
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  unfold ord_res in K. lra.
Qed.

Lemma ord_upper_step (s : R) (hs : 0 < s) :
  ord_drop s < phi4 s - phi4 (s/(1+s)).
Proof.
  assert (K : 0 < ord_res phi4 s).
  { apply (positive_step (ord_res phi4)
          (fun x => x^6*(x^2+5*x+5)/(30*(1+x)^5)) s hs).
    - zero_step.
    - diff_step.
    - intros x hx. apply Rdiv_lt_0_compat.
      + apply Rmult_lt_0_compat; [apply pow_lt; lra | nra].
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  unfold ord_res in K. lra.
Qed.

Lemma tri_lower_step (s : R) (hs : 0 < s) (hs' : s < 1) :
  tri_lo (s^2/(1-s)) - tri_lo (s^2/(1+s)) < tri_drop s.
Proof.
  assert (K : 0 < - tri_res tri_lo s).
  { apply (positive_step (fun x => - tri_res tri_lo x)
          (fun x => 32*x^10*(5-x^2)/(105*(1-x^2)^5)) s hs).
    - zero_step.
    - diff_step.
    - intros x hx. apply Rdiv_lt_0_compat.
      + apply Rmult_lt_0_compat; [|nra].
        apply Rmult_lt_0_compat; [lra | apply pow_lt; lra].
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; nra]. }
  unfold tri_res in K. lra.
Qed.

Lemma tri_upper_step (s : R) (hs : 0 < s) (hs' : s < 1) :
  tri_drop s < tri_hi (s^2/(1-s)) - tri_hi (s^2/(1+s)).
Proof.
  assert (K : 0 < tri_res tri_hi s).
  { apply (positive_step (tri_res tri_hi)
          (fun x => 8*x^8*(9-x^2)/(105*(1-x^2)^4)) s hs).
    - zero_step.
    - diff_step.
    - intros x hx. apply Rdiv_lt_0_compat.
      + apply Rmult_lt_0_compat; [|nra].
        apply Rmult_lt_0_compat; [lra | apply pow_lt; lra].
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; nra]. }
  unfold tri_res in K. lra.
Qed.
