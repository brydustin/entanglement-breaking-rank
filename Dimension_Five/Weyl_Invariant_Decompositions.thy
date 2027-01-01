theory Weyl_Invariant_Decompositions
  imports Symmetric_Planes Even_Covariant_Pairs
begin

section \<open>Decompositions that are invariant under the Weyl--Heisenberg operators\<close>

context
  fixes \<omega> :: "5 \<Rightarrow> complex"
  assumes \<omega>: "clock \<omega>"
begin

lemmas c5 = clock_facts[OF p5 \<omega>]

theorem no_covariant_pair:
  assumes C: "covariant_pair \<omega> \<tau> x y" and \<tau>: "\<tau> = t / (5 + t)" and t0: "t \<noteq> 0" and tb: "- 1 < t" "t < 1"
  shows False
proof -
  obtain x' y' where S: "covariant_pair \<omega> \<tau> x' y'" "symmetric_products x' y'" "symmetric_products (fourier \<omega> x') (fourier \<omega> y')"
    using symmetric_coordinates[OF \<omega> C \<tau> t0 tb] by blast
  have dt: "5 + t \<noteq> 0" using tb by simp
  have \<tau>0: "\<tau> \<noteq> 0" using \<tau> t0 dt by simp
  have l: "1 - 6 * \<tau> \<noteq> 0"
  proof
    assume "1 - 6 * \<tau> = 0"
    hence "5 + t = 6 * t" using dt unfolding \<tau> by (simp add: field_simps)
    thus False using tb by simp
  qed
  have k: "1 + 4 * \<tau> \<noteq> 0"
  proof
    assume "1 + 4 * \<tau> = 0"
    hence "5 + t = - 4 * t" using dt unfolding \<tau> by (simp add: field_simps)
    thus False using tb by simp
  qed
  show False using even_or_odd[OF \<omega> S(2,3) independent_pair[OF \<omega> S(1) \<tau> t0 tb]]
  proof (elim disjE conjE)
    assume "x' $ 4 = x' $ 1" "x' $ 3 = x' $ 2" "y' $ 4 = y' $ 1" "y' $ 3 = y' $ 2"
    from no_even_pair[OF \<omega> S(1) this l] show False using \<tau>0 by blast
  next
    assume "x' $ 0 = 0" "x' $ 4 = - x' $ 1" "x' $ 3 = - x' $ 2" "y' $ 0 = 0" "y' $ 4 = - y' $ 1" "y' $ 3 = - y' $ 2"
    from no_odd_pair[OF \<omega> S(1) this] show False using k by blast
  qed
qed

text \<open>The operator $D_h$ maps the term $x_ky_k^*$ to a multiple of another term, with the phase $c=a\bar b$.\<close>

definition permutes_terms :: "('n \<Rightarrow> complex ^ 5) \<Rightarrow> ('n \<Rightarrow> complex ^ 5) \<Rightarrow> 5 \<times> 5 \<Rightarrow> complex \<Rightarrow> bool" where
  "permutes_terms x y h c \<longleftrightarrow> (\<forall>k. \<exists>l a b. cmod a = 1 \<and> cmod b = 1 \<and> a * cnj b = c \<and> weyl \<omega> h (x k) = a *s x l \<and> weyl \<omega> h (y k) = b *s y l)"

lemma unit_cnj: "cmod a = 1 \<Longrightarrow> a * cnj a = 1" using complex_norm_square[of a] by simp

lemma permutes_terms_add:
  assumes "permutes_terms x y g c" "permutes_terms x y h c'"
  shows "permutes_terms x y (g + h) (c * c')"
  unfolding permutes_terms_def
proof
  fix k
  obtain l a b where 1: "cmod a = 1" "cmod b = 1" "a * cnj b = c'" "weyl \<omega> h (x k) = a *s x l" "weyl \<omega> h (y k) = b *s y l"
    using assms(2) unfolding permutes_terms_def by blast
  obtain m a' b' where 2: "cmod a' = 1" "cmod b' = 1" "a' * cnj b' = c" "weyl \<omega> g (x l) = a' *s x m" "weyl \<omega> g (y l) = b' *s y m"
    using assms(1) unfolding permutes_terms_def by blast
  let ?w = "\<omega> (snd g * fst h)"
  have w: "?w * cnj ?w = 1" by (rule unit_cnj[OF c5(2)])
  have e: "weyl \<omega> (g + h) v = cnj ?w *s weyl \<omega> g (weyl \<omega> h v)" for v
  proof -
    have "cnj ?w *s weyl \<omega> g (weyl \<omega> h v) = (?w * cnj ?w) *s weyl \<omega> (g + h) v" unfolding weyl_mult[OF p5 \<omega>] by (simp add: vec.scale_scale mult.commute)
    thus ?thesis unfolding w by simp
  qed
  show "\<exists>l a b. cmod a = 1 \<and> cmod b = 1 \<and> a * cnj b = c * c' \<and> weyl \<omega> (g + h) (x k) = a *s x l \<and> weyl \<omega> (g + h) (y k) = b *s y l"
  proof (intro exI conjI)
    show "cmod (cnj ?w * a * a') = 1" "cmod (cnj ?w * b * b') = 1" using 1 2 c5(2) by (simp_all add: norm_mult)
    show "(cnj ?w * a * a') * cnj (cnj ?w * b * b') = c * c'"
    proof -
      have "(cnj ?w * a * a') * cnj (cnj ?w * b * b') = (?w * cnj ?w) * ((a' * cnj b') * (a * cnj b))" by (simp add: mult_ac)
      thus ?thesis unfolding w 1(3) 2(3) by simp
    qed
    show "weyl \<omega> (g + h) (x k) = (cnj ?w * a * a') *s x m" "weyl \<omega> (g + h) (y k) = (cnj ?w * b * b') *s y m"
      unfolding e 1 weyl_scale[OF p5 \<omega>] 2 by (simp_all add: vec.scale_scale mult.assoc)
  qed
qed

lemma permutes_terms_nat: "permutes_terms x y h c \<Longrightarrow> permutes_terms x y (of_nat n * fst h, of_nat n * snd h) (c ^ n)"
proof (induction n)
  case 0
  show ?case unfolding permutes_terms_def
  proof
    fix k
    have "weyl \<omega> (of_nat 0 * fst h, of_nat 0 * snd h) v = v" for v using weyl_zero[OF p5 \<omega>, of v] by (simp add: zero_prod_def)
    thus "\<exists>l a b. cmod a = 1 \<and> cmod b = 1 \<and> a * cnj b = c ^ 0 \<and> weyl \<omega> (of_nat 0 * fst h, of_nat 0 * snd h) (x k) = a *s x l \<and> weyl \<omega> (of_nat 0 * fst h, of_nat 0 * snd h) (y k) = b *s y l"
      by (intro exI[of _ k] exI[of _ 1]) simp
  qed
next
  case (Suc n)
  have "permutes_terms x y (h + (of_nat n * fst h, of_nat n * snd h)) (c * c ^ n)" by (rule permutes_terms_add[OF Suc(2) Suc(1)[OF Suc(2)]])
  moreover have "h + (of_nat n * fst h, of_nat n * snd h) = (of_nat (Suc n) * fst h, of_nat (Suc n) * snd h)" by (simp add: prod_eq_iff algebra_simps)
  ultimately show ?case by simp
qed

theorem no_weyl_invariant_terms:
  fixes x y :: "'n \<Rightarrow> complex ^ 5"
  assumes u: "\<And>k. cinner (x k) (x k) = 1" "\<And>k. cinner (y k) (y k) = 1"
    and rel: "\<And>j k. j \<noteq> k \<Longrightarrow> cinner (x j) (x k) * cinner (y k) (y j) = of_real \<tau>"
    and \<tau>: "\<tau> = t / (5 + t)" and t0: "t \<noteq> 0" and tb: "- 1 < t" "t < 1"
    and X: "permutes_terms x y (1, 0) c1" and Z: "permutes_terms x y (0, d) c2" and d: "d \<noteq> 0"
  shows False
proof -
  have dt: "5 + t > 0" using tb by simp
  have \<tau>0: "\<tau> \<noteq> 0" using \<tau> t0 dt by simp
  have \<tau>1: "\<bar>\<tau>\<bar> \<noteq> 1" using dt tb unfolding \<tau> by (auto simp: abs_if field_simps split: if_splits)
  have uni: "c = c'" if P: "permutes_terms x y h c" "permutes_terms x y h c'" for h c c'
  proof -
    fix k
    obtain l a b where 1: "cmod a = 1" "cmod b = 1" "a * cnj b = c" "weyl \<omega> h (x k) = a *s x l" "weyl \<omega> h (y k) = b *s y l"
      using P(1) unfolding permutes_terms_def by blast
    obtain m a' b' where 2: "cmod a' = 1" "cmod b' = 1" "a' * cnj b' = c'" "weyl \<omega> h (x k) = a' *s x m" "weyl \<omega> h (y k) = b' *s y m"
      using P(2) unfolding permutes_terms_def by blast
    have e: "cinner (x l) (x l) * a = a' * cinner (x l) (x m)" "cinner (y l) (y l) * b = b' * cinner (y l) (y m)"
      using 1(4,5) 2(4,5) by (metis cinner_scale_right mult.commute)+
    have "l = m"
    proof (rule ccontr)
      assume lm: "l \<noteq> m"
      have n: "cmod (cinner (x l) (x m)) = 1" "cmod (cinner (y l) (y m)) = 1"
        using arg_cong[OF e(1), of cmod] arg_cong[OF e(2), of cmod] 1(1,2) 2(1,2) unfolding u by (simp_all add: norm_mult)
      have "cmod (cinner (x l) (x m) * cinner (y m) (y l)) = 1" using n cmod_cinner_commute[of "y m" "y l"] by (simp add: norm_mult)
      thus False unfolding rel[OF lm] using \<tau>1 by simp
    qed
    hence "a = a'" "b = b'" using e unfolding u by (simp_all add: u)
    thus ?thesis using 1(3) 2(3) by simp
  qed
  have c0: "permutes_terms x y (0, 0) 1" using permutes_terms_nat[OF X, of 0] by simp
  have five: "c ^ 5 = 1" if "permutes_terms x y h c" for h c
  proof -
    have "(of_nat 5 :: 5) = 0" by simp
    hence "permutes_terms x y (0, 0) (c ^ 5)" using permutes_terms_nat[OF that, of 5] by (simp only: mult_zero_left)
    thus ?thesis using uni c0 by blast
  qed
  obtain \<alpha> where \<alpha>: "c1 = \<omega> \<alpha>" using fifth_root[OF \<omega> five[OF X]] by blast
  have pw: "\<omega> a ^ n = \<omega> (a * of_nat n)" for a n by (induction n) (simp_all add: c5(1,3) distrib_left)
  obtain e where e: "d * e = 1" using residue_inverse[OF p5 d] by blast
  have Z': "\<exists>\<beta>. permutes_terms x y (0, 1) (\<omega> \<beta>)"
  proof -
    obtain n where n: "e = of_nat n" using residue_of_nat[OF p5] by blast
    have "permutes_terms x y (0, 1) (c2 ^ n)" using permutes_terms_nat[OF Z, of n] e unfolding n by (simp add: mult.commute)
    moreover obtain \<beta> where "c2 ^ n = \<omega> \<beta>" using fifth_root[OF \<omega> five[OF calculation]] by blast
    ultimately show ?thesis by auto
  qed
  then obtain \<beta> where \<beta>: "permutes_terms x y (0, 1) (\<omega> \<beta>)" by blast
  have all: "permutes_terms x y (a, b) (\<omega> (\<alpha> * a + \<beta> * b))" for a b
  proof -
    obtain n m where n: "a = of_nat n" "b = of_nat m" using residue_of_nat[OF p5] by metis
    show ?thesis using permutes_terms_add[OF permutes_terms_nat[OF X, of n] permutes_terms_nat[OF \<beta>, of m]]
      unfolding \<alpha> pw c5(1)[symmetric] n by simp
  qed
  fix k :: 'n
  define p where "p = (\<beta>, - \<alpha>)"
  have "covariant_pair \<omega> \<tau> (x k) (weyl \<omega> p (y k))"
    unfolding covariant_pair_def
  proof (intro conjI allI impI)
    show "cinner (x k) (x k) = 1" "cinner (weyl \<omega> p (y k)) (weyl \<omega> p (y k)) = 1" unfolding weyl_isometry[OF p5 \<omega>] by (rule u)+
    fix h :: "5 \<times> 5" assume h: "h \<noteq> 0"
    obtain l a b where 1: "cmod a = 1" "cmod b = 1" "a * cnj b = \<omega> (\<alpha> * fst h + \<beta> * snd h)" "weyl \<omega> h (x k) = a *s x l" "weyl \<omega> h (y k) = b *s y l"
      using all[of "fst h" "snd h"] unfolding permutes_terms_def prod.collapse by blast
    have kl: "k \<noteq> l"
    proof
      assume "k = l"
      hence f: "weyl \<omega> h (x k) = a *s x k" using 1(4) by simp
      obtain g where g: "symplectic h g \<noteq> 0"
      proof -
        have "fst h \<noteq> 0 \<or> snd h \<noteq> 0" using h by (simp add: prod_eq_iff)
        hence "symplectic h (0, 1) \<noteq> 0 \<or> symplectic h (1, 0) \<noteq> 0" by (auto simp: symplectic_def)
        thus thesis using that by blast
      qed
      have "cinner (x k) (weyl \<omega> g (x k)) = cinner (weyl \<omega> h (x k)) (weyl \<omega> h (weyl \<omega> g (x k)))" unfolding weyl_isometry[OF p5 \<omega>] ..
      also have "\<dots> = (a * cnj a) * (\<omega> (symplectic h g) * cinner (x k) (weyl \<omega> g (x k)))"
        unfolding weyl_commute[OF p5 \<omega>, of h g] f weyl_scale[OF p5 \<omega>] cinner_scale_left cinner_scale_right by (simp only: mult_ac)
      finally have "(\<omega> (symplectic h g) - 1) * cinner (x k) (weyl \<omega> g (x k)) = 0" unfolding unit_cnj[OF 1(1)] by (simp add: algebra_simps)
      hence z: "cinner (x k) (weyl \<omega> g (x k)) = 0" using g c5(4) by simp
      obtain m a' where m: "cmod a' = 1" "weyl \<omega> g (x k) = a' *s x m" using all[of "fst g" "snd g"] unfolding permutes_terms_def prod.collapse by blast
      have "a' * cinner (x k) (x m) = 0" using z unfolding m(2) cinner_scale_right .
      hence 0: "cinner (x k) (x m) = 0" using m(1) by auto
      show False
      proof (cases "k = m")
        case True thus False using 0 u(1)[of k] by simp
      next
        case False thus False using rel[OF False] 0 \<tau>0 by simp
      qed
    qed
    have s: "symplectic h p = \<alpha> * fst h + \<beta> * snd h" by (simp add: symplectic_def p_def algebra_simps)
    have "cinner (weyl \<omega> p (y k)) (weyl \<omega> h (weyl \<omega> p (y k))) = \<omega> (symplectic h p) * cinner (y k) (weyl \<omega> h (y k))"
      unfolding weyl_commute[OF p5 \<omega>, of h p] cinner_scale_right weyl_isometry[OF p5 \<omega>] ..
    hence "cinner (x k) (weyl \<omega> h (x k)) * cnj (cinner (weyl \<omega> p (y k)) (weyl \<omega> h (weyl \<omega> p (y k))))
        = (a * cnj b) * cnj (a * cnj b) * (cinner (x k) (x l) * cinner (y l) (y k))"
      unfolding s 1(3)[symmetric] 1(4,5) cinner_scale_right cinner_commute[where y = "y l" and x = "y k"] by (simp only: complex_cnj_mult mult_ac)
    also have "(a * cnj b) * cnj (a * cnj b) = 1" unfolding 1(3) by (rule unit_cnj[OF c5(2)])
    finally show "cinner (x k) (weyl \<omega> h (x k)) * cnj (cinner (weyl \<omega> p (y k)) (weyl \<omega> h (weyl \<omega> p (y k)))) = of_real \<tau>" unfolding rel[OF kl] by simp
  qed
  thus False by (rule no_covariant_pair[OF _ \<tau> t0 tb])
qed

end

end
