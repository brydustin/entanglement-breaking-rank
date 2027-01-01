theory Covariant_Pairs
  imports Entanglement_Breaking_Rank_Limit_Zero.Weyl_Heisenberg_Limits
begin

section \<open>Covariant decompositions\<close>

text \<open>Unit vectors $x,y$ with $\langle x,D_gx\rangle\overline{\langle y,D_gy\rangle}=\tau$ for all Weyl--Heisenberg operators
$D_g$ with $g\neq0$.\<close>

definition covariant_pair :: "('d \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> complex ^ ('d::{finite, comm_ring_1}) \<Rightarrow> complex ^ ('d::{finite, comm_ring_1}) \<Rightarrow> bool" where
  "covariant_pair \<omega> \<tau> x y \<longleftrightarrow> cinner x x = 1 \<and> cinner y y = 1 \<and>
     (\<forall>g. g \<noteq> 0 \<longrightarrow> cinner x (weyl \<omega> g x) * cnj (cinner y (weyl \<omega> g y)) = of_real \<tau>)"

context
  fixes \<omega> :: "'d::{finite, comm_ring_1} \<Rightarrow> complex"
  assumes p: "prime CARD('d)" and \<omega>: "clock \<omega>"
begin

lemmas cf = clock_facts[OF p \<omega>]

lemma cnj_clock: "cnj (\<omega> a) = \<omega> (- a)"
proof -
  have "\<omega> a * cnj (\<omega> a) = 1" using complex_norm_square[of "\<omega> a"] cf(2)[of a] by simp
  moreover have "\<omega> a * \<omega> (- a) = 1" using cf(1)[of a "- a"] cf(3) by simp
  moreover have "\<omega> a \<noteq> 0" using cf(2)[of a] by auto
  ultimately show ?thesis by (metis mult_left_cancel)
qed

lemma sum_clock: "(\<Sum>b\<in>UNIV. \<omega> (b * s)) = (if s = 0 then of_nat CARD('d) else 0)"
proof (cases "s = 0")
  case False
  let ?S = "\<Sum>b\<in>UNIV. \<omega> (b * s)"
  have "bij (\<lambda>b :: 'd. b + 1)" by (rule bij_betw_byWitness[where f' = "\<lambda>x. x - 1"]) auto
  hence "(\<Sum>b\<in>UNIV. \<omega> ((b + 1) * s)) = ?S" by (rule sum.reindex_bij_betw)
  hence "\<omega> s * ?S = ?S" unfolding distrib_right cf(1) sum_distrib_left mult_1 by (simp only: mult.commute)
  hence "(\<omega> s - 1) * ?S = 0" by (simp add: algebra_simps)
  thus ?thesis using False cf(4)[of s] by simp
qed (simp add: cf(3))

lemma weyl_inner: "cinner x (weyl \<omega> (a, b) y) = (\<Sum>u\<in>UNIV. \<omega> (b * u) * (cnj (x $ (u + a)) * y $ u))"
proof -
  have "bij (\<lambda>u :: 'd. u + a)" by (rule bij_betw_byWitness[where f' = "\<lambda>x. x - a"]) auto
  hence "(\<Sum>u\<in>UNIV. cnj (x $ (u + a)) * (\<omega> (b * (u + a - a)) * y $ (u + a - a))) = (\<Sum>i\<in>UNIV. cnj (x $ i) * (\<omega> (b * (i - a)) * y $ (i - a)))"
    by (rule sum.reindex_bij_betw)
  thus ?thesis unfolding cinner_def weyl_def by (simp add: mult_ac)
qed

text \<open>Fourier inversion in the second index.\<close>

lemma weyl_correlation:
  "(\<Sum>b\<in>UNIV. \<omega> (b * s) * (cinner x (weyl \<omega> (a, b) x') * cnj (cinner y (weyl \<omega> (a, b) y'))))
     = of_nat CARD('d) * (\<Sum>u\<in>UNIV. cnj (x $ (u + a)) * x' $ u * (y $ (u + s + a) * cnj (y' $ (u + s))))"
proof -
  let ?f = "\<lambda>u. cnj (x $ (u + a)) * x' $ u" and ?h = "\<lambda>v. y $ (v + a) * cnj (y' $ v)"
  have "(\<Sum>b\<in>UNIV. \<omega> (b * s) * (cinner x (weyl \<omega> (a, b) x') * cnj (cinner y (weyl \<omega> (a, b) y'))))
      = (\<Sum>b\<in>UNIV. \<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. \<omega> (b * (s + u - v)) * (?f u * ?h v))"
  proof (intro sum.cong refl)
    fix b
    have w: "\<omega> (b * s) * (\<omega> (b * u) * cnj (\<omega> (b * v))) = \<omega> (b * (s + u - v))" for u v
      unfolding cnj_clock cf(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
    have "\<omega> (b * s) * (cinner x (weyl \<omega> (a, b) x') * cnj (cinner y (weyl \<omega> (a, b) y')))
        = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. \<omega> (b * s) * ((\<omega> (b * u) * ?f u) * cnj (\<omega> (b * v) * (cnj (y $ (v + a)) * y' $ v))))"
      unfolding weyl_inner cnj_sum unfolding sum_product unfolding sum_distrib_left ..
    also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. \<omega> (b * (s + u - v)) * (?f u * ?h v))"
      unfolding w[symmetric] by (intro sum.cong refl) (simp add: mult_ac)
    finally show "\<omega> (b * s) * (cinner x (weyl \<omega> (a, b) x') * cnj (cinner y (weyl \<omega> (a, b) y'))) = \<dots>" .
  qed
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. (\<Sum>b\<in>UNIV. \<omega> (b * (s + u - v))) * (?f u * ?h v))"
    unfolding sum_distrib_right by (rule sum_rotate)
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. if v = u + s then of_nat CARD('d) * (?f u * ?h v) else 0)"
    unfolding sum_clock by (intro sum.cong refl) (auto simp: algebra_simps)
  also have "\<dots> = (\<Sum>u\<in>UNIV. of_nat CARD('d) * (?f u * ?h (u + s)))" by simp
  finally show ?thesis unfolding sum_distrib_left by (simp add: mult_ac)
qed

lemma covariant_correlation:
  assumes C: "covariant_pair \<omega> \<tau> x y"
  shows "of_nat CARD('d) * (\<Sum>u\<in>UNIV. cnj (x $ (u + a)) * x $ u * (y $ (u + s + a) * cnj (y $ (u + s))))
     = (if a = 0 then 1 - of_real \<tau> else 0) + (if s = 0 then of_nat CARD('d) * of_real \<tau> else 0)"
proof -
  have P: "cinner x (weyl \<omega> g x) * cnj (cinner y (weyl \<omega> g y)) = of_real \<tau> + (if g = 0 then 1 - of_real \<tau> else 0)" for g
    
  proof (cases "g = 0")
    case True
    thus ?thesis using C unfolding covariant_pair_def by (simp add: weyl_zero[OF p \<omega>])
  next
    case False
    hence "cinner x (weyl \<omega> g x) * cnj (cinner y (weyl \<omega> g y)) = of_real \<tau>" using C unfolding covariant_pair_def by blast
    thus ?thesis using False by (simp only: if_False add_0_right)
  qed
  have "(\<Sum>b\<in>UNIV. \<omega> (b * s) * (of_real \<tau> + (if (a, b) = 0 then 1 - of_real \<tau> else 0)))
      = (\<Sum>b\<in>UNIV. \<omega> (b * s)) * of_real \<tau> + (\<Sum>b\<in>(UNIV :: 'd set). if b = 0 then (if a = 0 then 1 - of_real \<tau> else 0) else 0)"
  proof -
    have "(\<Sum>b\<in>UNIV. \<omega> (b * s) * (of_real \<tau> + (if (a, b) = 0 then 1 - of_real \<tau> else 0)))
        = (\<Sum>b\<in>UNIV. \<omega> (b * s) * of_real \<tau> + (if b = 0 then (if a = 0 then 1 - of_real \<tau> else 0) else 0))"
      by (intro sum.cong refl) (auto simp: algebra_simps zero_prod_def cf(3))
    thus ?thesis unfolding sum.distrib sum_distrib_right .
  qed
  thus ?thesis unfolding weyl_correlation[symmetric] P sum_clock by (simp add: add.commute)
qed

lemma scaled_cases:
  "W * a = 1 \<Longrightarrow> W * b = c \<Longrightarrow> W * ((if P then a else 0) + (if Q then b else 0)) = (if P then 1 else 0) + c * (if Q then 1 else 0)"
  for W a b c :: complex
  by (simp add: distrib_left)

text \<open>The orbit of a covariant pair is a decomposition.\<close>

theorem covariant_decomposition:
  assumes C: "covariant_pair \<omega> \<tau> x y" and \<tau>: "\<tau> = t / (real CARD('d) + t)" and dt: "0 < real CARD('d) + t"
  shows "square_decomposition t (\<lambda>g. of_real (sqrt ((real CARD('d) + t) / real CARD('d))) *s weyl \<omega> g x) (\<lambda>g. weyl \<omega> g y)"
  unfolding square_decomposition_def
proof (intro allI)
  fix i j k l :: 'd
  let ?d = "real CARD('d)" and ?W = "(real CARD('d) + t) / real CARD('d)"
  have W: "complex_of_real (sqrt ?W) * of_real (sqrt ?W) = of_real ?W" unfolding of_real_mult[symmetric] using dt by simp
  have "(\<Sum>m\<in>UNIV. (of_real (sqrt ?W) *s weyl \<omega> m x) $ i * cnj ((of_real (sqrt ?W) *s weyl \<omega> m x) $ k) * (weyl \<omega> m y $ j * cnj (weyl \<omega> m y $ l)))
      = of_real ?W * (\<Sum>m\<in>UNIV. weyl \<omega> m x $ i * cnj (weyl \<omega> m x $ k) * (weyl \<omega> m y $ j * cnj (weyl \<omega> m y $ l)))"
    unfolding W[symmetric] sum_distrib_left by (intro sum.cong refl) (simp add: mult_ac)
  also have "(\<Sum>m\<in>UNIV. weyl \<omega> m x $ i * cnj (weyl \<omega> m x $ k) * (weyl \<omega> m y $ j * cnj (weyl \<omega> m y $ l)))
      = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<omega> (b * (i - k + j - l)) * (x $ (i - a) * cnj (x $ (k - a)) * (y $ (j - a) * cnj (y $ (l - a)))))"
  proof -
    have w: "\<omega> (b * (i - a)) * cnj (\<omega> (b * (k - a))) * (\<omega> (b * (j - a)) * cnj (\<omega> (b * (l - a)))) = \<omega> (b * (i - k + j - l))" for a b
      unfolding cnj_clock cf(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
    show ?thesis unfolding sum_pair
    proof (intro sum.cong refl)
      fix a b
      have "weyl \<omega> (a, b) x $ i * cnj (weyl \<omega> (a, b) x $ k) * (weyl \<omega> (a, b) y $ j * cnj (weyl \<omega> (a, b) y $ l))
          = (\<omega> (b * (i - a)) * cnj (\<omega> (b * (k - a))) * (\<omega> (b * (j - a)) * cnj (\<omega> (b * (l - a)))))
            * (x $ (i - a) * cnj (x $ (k - a)) * (y $ (j - a) * cnj (y $ (l - a))))" by (simp add: weyl_def mult_ac)
      thus "weyl \<omega> (a, b) x $ i * cnj (weyl \<omega> (a, b) x $ k) * (weyl \<omega> (a, b) y $ j * cnj (weyl \<omega> (a, b) y $ l))
          = \<omega> (b * (i - k + j - l)) * (x $ (i - a) * cnj (x $ (k - a)) * (y $ (j - a) * cnj (y $ (l - a))))" unfolding w .
    qed
  qed
  also have "\<dots> = (if i + j = k + l then of_nat CARD('d) * (\<Sum>a\<in>UNIV. x $ (i - a) * cnj (x $ (k - a)) * (y $ (j - a) * cnj (y $ (l - a)))) else 0)"
  proof -
    have "i - k + j - l = 0 \<longleftrightarrow> i + j = k + l" by (auto simp: algebra_simps)
    thus ?thesis unfolding sum_distrib_right[symmetric] sum_clock by (simp add: sum_distrib_left)
  qed
  also have "\<dots> = (if i = k \<and> j = l then 1 - of_real \<tau> else 0) + (if i = l \<and> j = k then of_nat CARD('d) * of_real \<tau> else 0)"
  proof (cases "i + j = k + l")
    case True
    have l: "l = i + j - k" using True by (simp add: algebra_simps)
    have "bij (\<lambda>u :: 'd. i - u)" by (rule bij_betw_byWitness[where f' = "\<lambda>u. i - u"]) auto
    hence "(\<Sum>u\<in>UNIV. x $ (i - (i - u)) * cnj (x $ (k - (i - u))) * (y $ (j - (i - u)) * cnj (y $ (l - (i - u)))))
        = (\<Sum>a\<in>UNIV. x $ (i - a) * cnj (x $ (k - a)) * (y $ (j - a) * cnj (y $ (l - a))))" by (rule sum.reindex_bij_betw)
    moreover have "x $ (i - (i - u)) * cnj (x $ (k - (i - u))) * (y $ (j - (i - u)) * cnj (y $ (l - (i - u))))
        = cnj (x $ (u + (k - i))) * x $ u * (y $ (u + (j - k) + (k - i)) * cnj (y $ (u + (j - k))))" for u
    proof -
      have "i - (i - u) = u" "k - (i - u) = u + (k - i)" "j - (i - u) = u + (j - k) + (k - i)" "l - (i - u) = u + (j - k)" unfolding l by (simp_all add: algebra_simps)
      thus ?thesis by (simp only: mult_ac)
    qed
    ultimately have "of_nat CARD('d) * (\<Sum>a\<in>UNIV. x $ (i - a) * cnj (x $ (k - a)) * (y $ (j - a) * cnj (y $ (l - a))))
        = (if k - i = 0 then 1 - of_real \<tau> else 0) + (if j - k = 0 then of_nat CARD('d) * of_real \<tau> else 0)"
      using covariant_correlation[OF C, of "k - i" "j - k"] by (simp only:)
    moreover have "k - i = 0 \<longleftrightarrow> i = k \<and> j = l" "j - k = 0 \<longleftrightarrow> i = l \<and> j = k" using True by auto
    ultimately show ?thesis using True by (simp only: if_True simp_thms)
  next
    case False
    hence "\<not> (i = k \<and> j = l)" "\<not> (i = l \<and> j = k)" by (auto simp: add.commute)
    thus ?thesis using False by (simp only: if_False add_0_right)
  qed
  finally show "(\<Sum>m\<in>UNIV. (of_real (sqrt ?W) *s weyl \<omega> m x) $ i * cnj ((of_real (sqrt ?W) *s weyl \<omega> m x) $ k) * (weyl \<omega> m y $ j * cnj (weyl \<omega> m y $ l)))
      = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)"
  proof -
    assume e: "(\<Sum>m\<in>UNIV. (of_real (sqrt ?W) *s weyl \<omega> m x) $ i * cnj ((of_real (sqrt ?W) *s weyl \<omega> m x) $ k) * (weyl \<omega> m y $ j * cnj (weyl \<omega> m y $ l)))
      = of_real ?W * ((if i = k \<and> j = l then 1 - of_real \<tau> else 0) + (if i = l \<and> j = k then of_nat CARD('d) * of_real \<tau> else 0))"
    have "?W * (1 - \<tau>) = 1" "?W * (?d * \<tau>) = t" 
    proof -
      have n: "?d + t \<noteq> 0" "?d \<noteq> 0" using dt by simp_all
      have "1 - t / (?d + t) = ?d / (?d + t)" using n by (simp add: diff_divide_eq_iff)
      thus "?W * (1 - \<tau>) = 1" "?W * (?d * \<tau>) = t" unfolding \<tau> using n by simp_all
    qed
    hence "complex_of_real (?W * (1 - \<tau>)) = of_real 1" "complex_of_real (?W * (?d * \<tau>)) = of_real t" by (simp_all only:)
    hence "of_real ?W * (1 - complex_of_real \<tau>) = 1" "of_real ?W * (of_nat CARD('d) * complex_of_real \<tau>) = of_real t"
      by (simp_all only: of_real_mult of_real_diff of_real_1 of_real_of_nat_eq)
    thus ?thesis unfolding e by (rule scaled_cases)
  qed
qed

text \<open>Overlaps of $x$ and $y$.\<close>

lemma covariant_overlaps:
  assumes C: "covariant_pair \<omega> \<tau> x y" and \<tau>: "\<tau> = t / (real CARD('d) + t)" and dt: "0 < real CARD('d) + t" and t0: "t \<noteq> 0" and t2: "t\<^sup>2 \<noteq> 1"
  shows "(real CARD('d) + t) * (cmod (cinner y x))\<^sup>2 = 1 + t * real CARD('d)"
    and "g \<noteq> 0 \<Longrightarrow> (real CARD('d) + t) * (cmod (cinner x (weyl \<omega> g y)))\<^sup>2 = 1"
    and "g \<noteq> 0 \<Longrightarrow> (real CARD('d) + t) * (cmod (cinner y (weyl \<omega> g x)))\<^sup>2 = 1"
    and "g \<noteq> 0 \<Longrightarrow> cinner x (weyl \<omega> g x) * cinner y (weyl \<omega> g y) = of_real t * (cinner x (weyl \<omega> g y) * cinner y (weyl \<omega> g x))"
proof -
  let ?D = "real CARD('d) + t" and ?W = "(real CARD('d) + t) / real CARD('d)"
  let ?s = "complex_of_real (sqrt ?W)"
  have d0: "0 < real CARD('d)" by simp
  have W: "?s * ?s = of_real ?W" unfolding of_real_mult[symmetric] using dt by simp
  have W0: "complex_of_real ?W \<noteq> 0" unfolding of_real_eq_0_iff using dt d0 by simp
  note S = covariant_decomposition[OF C \<tau> dt]
  have u: "cinner (weyl \<omega> g x) (weyl \<omega> g x) = 1" "cinner (weyl \<omega> g y) (weyl \<omega> g y) = 1" for g
    using C unfolding weyl_isometry[OF p \<omega>] covariant_pair_def by blast+
  have T: "?D * (cmod (cinner (weyl \<omega> m y) (weyl \<omega> m' x)))\<^sup>2 = 1 + (if m = m' then t * real CARD('d) else 0)" for m m'
  proof -
    let ?K = "cinner (weyl \<omega> m y) (weyl \<omega> m' x)" and ?K' = "cinner (weyl \<omega> m' x) (weyl \<omega> m y)"
    have "complex_of_real ?D * ((?s * ?K) * (cnj ?s * ?K')) = 1 * (cnj ?s * (?s * 1)) + (if m = m' then of_real t * of_real ?D else 0)"
      using trace_relation[OF S t0, of m m'] dt unfolding cinner_scale_left cinner_scale_right u by simp
    hence "complex_of_real ?D * ((?s * ?s) * (?K * ?K')) = ?s * ?s + (if m = m' then of_real t * of_real ?D else 0)"
      unfolding complex_cnj_complex_of_real by (simp only: mult_ac mult_1 mult_1_right)
    hence "complex_of_real (?W * (?D * (cmod ?K)\<^sup>2)) = of_real (?W + (if m = m' then t * ?D else 0))"
      unfolding W cinner_mult_flip by (cases "m = m'") (simp_all only: simp_thms of_real_mult of_real_add of_real_0 if_True if_False mult_ac)
    hence "?W * (?D * (cmod ?K)\<^sup>2) = ?W + (if m = m' then t * ?D else 0)" unfolding of_real_eq_iff .
    also have "\<dots> = ?W * (1 + (if m = m' then t * real CARD('d) else 0))" using d0 by (simp add: field_simps)
    finally show ?thesis by (rule mult_left_cancel[THEN iffD1, rotated]) (use dt d0 in simp)
  qed
  show "?D * (cmod (cinner y x))\<^sup>2 = 1 + t * real CARD('d)" using T[of 0 0] unfolding weyl_zero[OF p \<omega>] by simp
  assume g: "g \<noteq> 0"
  show "?D * (cmod (cinner y (weyl \<omega> g x)))\<^sup>2 = 1" using T[of 0 g] g unfolding weyl_zero[OF p \<omega>] by simp
  show "?D * (cmod (cinner x (weyl \<omega> g y)))\<^sup>2 = 1" using T[of g 0] g unfolding weyl_zero[OF p \<omega>] cmod_cinner_commute[of x] by simp
  have "of_real ?W * (cinner x (weyl \<omega> g x) * cinner y (weyl \<omega> g y)) = of_real ?W * (of_real t * (cinner x (weyl \<omega> g y) * cinner y (weyl \<omega> g x)))"
    using flip_relation[OF S t2, of 0 g] g unfolding weyl_zero[OF p \<omega>] cinner_scale_left cinner_scale_right W[symmetric] by (simp add: mult_ac)
  thus "cinner x (weyl \<omega> g x) * cinner y (weyl \<omega> g y) = of_real t * (cinner x (weyl \<omega> g y) * cinner y (weyl \<omega> g x))"
    by (rule mult_left_cancel[THEN iffD1, rotated]) (rule W0)
qed

section \<open>Symmetries\<close>

text \<open>A unitary that permutes the operators $D_g$ up to phases maps covariant pairs to covariant pairs.\<close>

lemma covariant_image:
  assumes C: "covariant_pair \<omega> \<tau> x y" and U: "\<And>u v. cinner (U u) (U v) = cinner u v" and s: "\<And>c v. U (c *s v) = c *s U v"
    and \<sigma>: "\<And>g v. weyl \<omega> g (U v) = c g *s U (weyl \<omega> (\<sigma> g) v)" "\<And>g. cmod (c g) = 1" "\<And>g. g \<noteq> 0 \<Longrightarrow> \<sigma> g \<noteq> 0"
  shows "covariant_pair \<omega> \<tau> (U x) (U y)"
  unfolding covariant_pair_def
proof (intro conjI allI impI)
  show "cinner (U x) (U x) = 1" "cinner (U y) (U y) = 1" using C unfolding U covariant_pair_def by blast+
  fix g :: "'d \<times> 'd" assume "g \<noteq> 0"
  hence e: "cinner x (weyl \<omega> (\<sigma> g) x) * cnj (cinner y (weyl \<omega> (\<sigma> g) y)) = of_real \<tau>" using C \<sigma>(3) unfolding covariant_pair_def by blast
  have "cinner (U x) (weyl \<omega> g (U x)) * cnj (cinner (U y) (weyl \<omega> g (U y)))
      = (c g * cnj (c g)) * (cinner x (weyl \<omega> (\<sigma> g) x) * cnj (cinner y (weyl \<omega> (\<sigma> g) y)))"
    unfolding \<sigma>(1) cinner_scale_right U by (simp add: mult_ac)
  also have "c g * cnj (c g) = 1" using complex_norm_square[of "c g"] \<sigma>(2)[of g] by simp
  finally show "cinner (U x) (weyl \<omega> g (U x)) * cnj (cinner (U y) (weyl \<omega> g (U y))) = of_real \<tau>" unfolding e by simp
qed

lemma covariant_shift:
  assumes C: "covariant_pair \<omega> \<tau> x y"
  shows "covariant_pair \<omega> \<tau> (weyl \<omega> h x) (weyl \<omega> h y)"
  by (rule covariant_image[OF C weyl_isometry[OF p \<omega>] weyl_scale[OF p \<omega>] weyl_commute[OF p \<omega>] cf(2)]) assumption

definition fourier :: "complex ^ ('d::{finite, comm_ring_1}) \<Rightarrow> complex ^ ('d::{finite, comm_ring_1})" where
  "fourier v = (\<chi> i. (\<Sum>u\<in>UNIV. \<omega> (i * u) * v $ u) / of_real (sqrt (real CARD('d))))"

lemma fourier_scale: "fourier (c *s v) = c *s fourier v"
  by (simp add: fourier_def vec_eq_iff sum_distrib_left mult_ac)

lemma fourier_isometry: "cinner (fourier u) (fourier v) = cinner u v"
proof -
  let ?r = "complex_of_real (sqrt (real CARD('d)))"
  have r: "?r * ?r = of_nat CARD('d)" by (simp flip: of_real_mult)
  have w: "cnj (\<omega> (i * a)) * \<omega> (i * b) = \<omega> (i * (b - a))" for i a b
    unfolding cnj_clock cf(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
  have "cinner (fourier u) (fourier v) = (\<Sum>i\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<omega> (i * (b - a)) * (cnj (u $ a) * v $ b) / (?r * ?r))"
    unfolding cinner_def
  proof (intro sum.cong refl)
    fix i
    have "cnj (fourier u $ i) * fourier v $ i = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. cnj (\<omega> (i * a) * u $ a) * (\<omega> (i * b) * v $ b)) / (?r * ?r)"
      unfolding fourier_def vec_lambda_beta complex_cnj_divide complex_cnj_complex_of_real cnj_sum times_divide_times_eq sum_product ..
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<omega> (i * (b - a)) * (cnj (u $ a) * v $ b) / (?r * ?r))"
      unfolding sum_divide_distrib w[symmetric] by (intro sum.cong refl) (simp add: mult_ac)
    finally show "cnj (fourier u $ i) * fourier v $ i = \<dots>" .
  qed
  also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. (\<Sum>i\<in>UNIV. \<omega> (i * (b - a))) * (cnj (u $ a) * v $ b) / (?r * ?r))"
    unfolding sum_distrib_right sum_divide_distrib by (rule sum_rotate)
  also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if b = a then cnj (u $ a) * v $ b else 0)"
    unfolding sum_clock r by (intro sum.cong refl) simp
  finally show ?thesis unfolding cinner_def by simp
qed

lemma fourier_weyl: "weyl \<omega> g (fourier v) = \<omega> (- (fst g * snd g)) *s fourier (weyl \<omega> (snd g, - fst g) v)"
proof -
  obtain a b where g: "g = (a, b)" by (cases g)
  have "weyl \<omega> g (fourier v) $ i = (\<omega> (- (fst g * snd g)) *s fourier (weyl \<omega> (snd g, - fst g) v)) $ i" for i
  proof -
    have "bij (\<lambda>u :: 'd. u + b)" by (rule bij_betw_byWitness[where f' = "\<lambda>x. x - b"]) auto
    hence "(\<Sum>u\<in>UNIV. \<omega> (i * u) * (\<omega> (- a * (u - b)) * v $ (u - b))) = (\<Sum>u\<in>UNIV. \<omega> (i * (u + b)) * (\<omega> (- a * (u + b - b)) * v $ (u + b - b)))"
      by (rule sum.reindex_bij_betw[symmetric])
    moreover have "\<omega> (- (a * b)) * (\<omega> (i * (u + b)) * (\<omega> (- a * (u + b - b)) * v $ (u + b - b))) = \<omega> (b * (i - a)) * (\<omega> ((i - a) * u) * v $ u)" for u
    proof -
      have "\<omega> (- (a * b)) * \<omega> (i * (u + b)) * \<omega> (- a * (u + b - b)) = \<omega> (b * (i - a)) * \<omega> ((i - a) * u)"
        unfolding cf(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
      thus ?thesis by (simp add: mult.assoc[symmetric])
    qed
    ultimately have "\<omega> (- (a * b)) * (\<Sum>u\<in>UNIV. \<omega> (i * u) * (\<omega> (- a * (u - b)) * v $ (u - b))) = \<omega> (b * (i - a)) * (\<Sum>u\<in>UNIV. \<omega> ((i - a) * u) * v $ u)"
      by (simp only: sum_distrib_left)
    thus ?thesis unfolding g fourier_def weyl_def by simp
  qed
  thus ?thesis unfolding vec_eq_iff by blast
qed

lemma covariant_fourier:
  assumes C: "covariant_pair \<omega> \<tau> x y" shows "covariant_pair \<omega> \<tau> (fourier x) (fourier y)"
  by (rule covariant_image[OF C fourier_isometry fourier_scale fourier_weyl cf(2)]) (auto simp: zero_prod_def prod_eq_iff)

definition chirp :: "'d \<Rightarrow> complex ^ ('d::{finite, comm_ring_1}) \<Rightarrow> complex ^ ('d::{finite, comm_ring_1})" where "chirp s v = (\<chi> i. \<omega> (s * (i * i)) * v $ i)"

lemma covariant_chirp:
  assumes C: "covariant_pair \<omega> \<tau> x y" shows "covariant_pair \<omega> \<tau> (chirp s x) (chirp s y)"
proof (rule covariant_image[OF C])
  show "cinner (chirp s u) (chirp s v) = cinner u v" for u v
  proof -
    have e: "cnj (\<omega> a * z) * (\<omega> a * z') = cnj z * z'" for a z z'
    proof -
      have "cnj (\<omega> a * z) * (\<omega> a * z') = (\<omega> a * cnj (\<omega> a)) * (cnj z * z')" by (simp add: mult_ac)
      also have "\<omega> a * cnj (\<omega> a) = 1" using complex_norm_square[of "\<omega> a"] cf(2)[of a] by simp
      finally show ?thesis by simp
    qed
    show ?thesis unfolding cinner_def chirp_def vec_lambda_beta e ..
  qed
  show "chirp s (c *s v) = c *s chirp s v" for c v by (simp add: chirp_def vec_eq_iff mult_ac)
  show "weyl \<omega> g (chirp s v) = \<omega> (- (s * (fst g * fst g))) *s chirp s (weyl \<omega> (fst g, snd g - 2 * s * fst g) v)" for g v
  proof -
    have "\<omega> (snd g * (i - fst g)) * (\<omega> (s * ((i - fst g) * (i - fst g))) * v $ (i - fst g))
        = \<omega> (- (s * (fst g * fst g))) * (\<omega> (s * (i * i)) * (\<omega> ((snd g - 2 * s * fst g) * (i - fst g)) * v $ (i - fst g)))" for i
    proof -
      have "\<omega> (snd g * (i - fst g)) * \<omega> (s * ((i - fst g) * (i - fst g))) = \<omega> (- (s * (fst g * fst g))) * \<omega> (s * (i * i)) * \<omega> ((snd g - 2 * s * fst g) * (i - fst g))"
        unfolding cf(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
      thus ?thesis by (simp add: mult.assoc[symmetric])
    qed
    thus ?thesis by (simp add: chirp_def weyl_def vec_eq_iff)
  qed
  show "cmod (\<omega> (- (s * (fst g * fst g)))) = 1" for g :: "'d \<times> 'd" by (rule cf(2))
  show "(fst g, snd g - 2 * s * fst g) \<noteq> 0" if "g \<noteq> 0" for g using that by (auto simp: zero_prod_def prod_eq_iff)
qed

end

end
