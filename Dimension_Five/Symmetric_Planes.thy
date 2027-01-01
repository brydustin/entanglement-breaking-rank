theory Symmetric_Planes
  imports Even_Or_Odd
begin

section \<open>Symmetric coordinates\<close>

text \<open>The products $\overline{v_u}v'_u$ with $v,v'\in\{x,y\}$ are invariant under $u\mapsto-u$.\<close>

definition symmetric_products :: "complex ^ 5 \<Rightarrow> complex ^ 5 \<Rightarrow> bool" where
  "symmetric_products x y \<longleftrightarrow> (\<forall>u. \<forall>v\<in>{x, y}. \<forall>v'\<in>{x, y}. cnj (v $ (- u)) * v' $ (- u) = cnj (v $ u) * v' $ u)"

lemma symmetric_products_phases:
  assumes S: "symmetric_products x y" and c: "\<And>u. cmod (c u) = 1" and x': "\<And>u. x' $ u = c u * x $ u" "\<And>u. y' $ u = c u * y $ u"
  shows "symmetric_products x' y'"
proof -
  have e: "cnj (c u * z) * (c u * z') = cnj z * z'" for u z z'
  proof -
    have "cnj (c u * z) * (c u * z') = (c u * cnj (c u)) * (cnj z * z')" by (simp add: mult_ac)
    also have "c u * cnj (c u) = 1" using complex_norm_square[of "c u"] c[of u] by simp
    finally show ?thesis by simp
  qed
  have "cnj (v $ (- u)) * v' $ (- u) = cnj (v $ u) * v' $ u" if "v \<in> {x, y}" "v' \<in> {x, y}" for u v v'
    using S that unfolding symmetric_products_def by blast
  hence "\<forall>v\<in>{x, y}. \<forall>v'\<in>{x, y}. cnj (c (- u) * v $ (- u)) * (c (- u) * v' $ (- u)) = cnj (c u * v $ u) * (c u * v' $ u)" for u unfolding e by blast
  thus ?thesis unfolding symmetric_products_def by (simp add: x')
qed

context
  fixes \<omega> :: "5 \<Rightarrow> complex"
  assumes \<omega>: "clock \<omega>"
begin

lemmas c5 = clock_facts[OF p5 \<omega>]

lemma symmetric_coordinates:
  assumes C: "covariant_pair \<omega> \<tau> x y" and \<tau>: "\<tau> = t / (5 + t)" and t0: "t \<noteq> 0" and tb: "- 1 < t" "t < 1"
  shows "\<exists>x' y'. covariant_pair \<omega> \<tau> x' y' \<and> symmetric_products x' y' \<and> symmetric_products (fourier \<omega> x') (fourier \<omega> y')"
proof -
  have sh: "\<exists>c. symmetric_products (weyl \<omega> (- c, 0) x) (weyl \<omega> (- c, 0) y)" if C: "covariant_pair \<omega> \<tau> x y" for x y
  proof -
    obtain c where c: "\<forall>k\<in>{1, 2}. \<forall>v\<in>{x, y}. \<forall>v'\<in>{x, y}. \<omega> (- (k * c)) * cinner v (weyl \<omega> (0, k) v') = cnj (\<omega> (- (k * c)) * cinner v' (weyl \<omega> (0, k) v))"
      using line_phase[OF \<omega> C \<tau> t0 tb] by blast
    have "symmetric_products (weyl \<omega> (- c, 0) x) (weyl \<omega> (- c, 0) y)"
      unfolding symmetric_products_def using symmetric_line[OF \<omega> c, where b = 0] by blast
    thus ?thesis ..
  qed
  obtain c where c: "symmetric_products (weyl \<omega> (- c, 0) x) (weyl \<omega> (- c, 0) y)" using sh[OF C] by blast
  define x1 y1 where "x1 = weyl \<omega> (- c, 0) x" and "y1 = weyl \<omega> (- c, 0) y"
  have C1: "covariant_pair \<omega> \<tau> x1 y1" unfolding x1_def y1_def by (rule covariant_shift[OF p5 \<omega> C])
  obtain d where d: "symmetric_products (weyl \<omega> (- d, 0) (fourier \<omega> x1)) (weyl \<omega> (- d, 0) (fourier \<omega> y1))"
    using sh[OF covariant_fourier[OF p5 \<omega> C1]] by blast
  define x2 y2 where "x2 = weyl \<omega> (0, d) x1" and "y2 = weyl \<omega> (0, d) y1"
  have C2: "covariant_pair \<omega> \<tau> x2 y2" unfolding x2_def y2_def by (rule covariant_shift[OF p5 \<omega> C1])
  have F: "weyl \<omega> (- d, 0) (fourier \<omega> v) = fourier \<omega> (weyl \<omega> (0, d) v)" for v
    unfolding fourier_weyl[OF p5 \<omega>] by (simp add: c5(3))
  have "symmetric_products (fourier \<omega> x2) (fourier \<omega> y2)" using d unfolding F x2_def y2_def .
  moreover have "symmetric_products x2 y2"
  proof (rule symmetric_products_phases)
    show "symmetric_products x1 y1" using c unfolding x1_def y1_def .
    show "cmod (\<omega> (d * u)) = 1" for u by (rule c5(2))
    show "x2 $ u = \<omega> (d * u) * x1 $ u" "y2 $ u = \<omega> (d * u) * y1 $ u" for u unfolding x2_def y2_def by (simp_all add: weyl_def)
  qed
  ultimately show ?thesis using C2 by blast
qed

lemma independent_pair:
  assumes C: "covariant_pair \<omega> \<tau> x y" and \<tau>: "\<tau> = t / (5 + t)" and t0: "t \<noteq> 0" and tb: "- 1 < t" "t < 1"
  shows "\<exists>i j. x $ i * y $ j \<noteq> x $ j * y $ i"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence e: "x $ i * y $ j = x $ j * y $ i" for i j by blast
  have "cinner x y * cinner y x = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (x $ i) * y $ i * (cnj (y $ j) * x $ j))" unfolding cinner_def sum_product ..
  also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (x $ i) * x $ i * (cnj (y $ j) * y $ j))"
  proof (intro sum.cong refl)
    fix i j show "cnj (x $ i) * y $ i * (cnj (y $ j) * x $ j) = cnj (x $ i) * x $ i * (cnj (y $ j) * y $ j)" using e[of i j] by algebra
  qed
  also have "\<dots> = cinner x x * cinner y y" unfolding cinner_def sum_product ..
  also have "\<dots> = 1" using C unfolding covariant_pair_def by simp
  finally have "complex_of_real ((cmod (cinner y x))\<^sup>2) = 1" unfolding complex_norm_square by (metis cinner_commute mult.commute)
  hence 1: "(cmod (cinner y x))\<^sup>2 = 1" by (simp only: of_real_eq_1_iff)
  have dt: "0 < real CARD(5) + t" and t2: "t\<^sup>2 \<noteq> 1" using tb by (auto simp: power2_eq_1_iff)
  have "\<tau> = t / (real CARD(5) + t)" using \<tau> by simp
  from covariant_overlaps(1)[OF p5 \<omega> C this dt t0 t2] show False unfolding 1 using tb by simp
qed

text \<open>In symmetric coordinates both vectors are even, or both are odd.\<close>

lemma even_or_odd:
  assumes S: "symmetric_products x y" and F: "symmetric_products (fourier \<omega> x) (fourier \<omega> y)" and ind: "\<exists>i j. x $ i * y $ j \<noteq> x $ j * y $ i"
  shows "x $ 4 = x $ 1 \<and> x $ 3 = x $ 2 \<and> y $ 4 = y $ 1 \<and> y $ 3 = y $ 2
    \<or> x $ 0 = 0 \<and> x $ 4 = - x $ 1 \<and> x $ 3 = - x $ 2 \<and> y $ 0 = 0 \<and> y $ 4 = - y $ 1 \<and> y $ 3 = - y $ 2"
proof -
  have sy: "cnj (a $ u) * b $ u = cnj (a $ (- u)) * b $ (- u)" if "symmetric_products v v'" "a \<in> {v, v'}" "b \<in> {v, v'}" for v v' a b u
    using that unfolding symmetric_products_def by metis
  have ph: "\<exists>\<theta>. cmod \<theta> = 1 \<and> v $ (- u) = \<theta> * v $ u \<and> v' $ (- u) = \<theta> * v' $ u" if "symmetric_products v v'" for v v' u
  proof (rule equal_forms)
    show "cnj (v $ u) * v $ u = cnj (v $ (- u)) * v $ (- u)" "cnj (v' $ u) * v' $ u = cnj (v' $ (- u)) * v' $ (- u)" "cnj (v $ u) * v' $ u = cnj (v $ (- u)) * v' $ (- u)"
      by (rule sy[OF that]; simp)+
  qed
  have m: "- (1 :: 5) = 4" "- (2 :: 5) = 3" by simp_all
  obtain \<theta>1 where 1: "cmod \<theta>1 = 1" "x $ 4 = \<theta>1 * x $ 1" "y $ 4 = \<theta>1 * y $ 1" using ph[OF S, of 1] unfolding m by blast
  obtain \<theta>2 where 2: "cmod \<theta>2 = 1" "x $ 3 = \<theta>2 * x $ 2" "y $ 3 = \<theta>2 * y $ 2" using ph[OF S, of 2] unfolding m by blast
  obtain \<alpha> where \<alpha>: "cmod \<alpha> = 1" "fourier \<omega> x $ 4 = \<alpha> * fourier \<omega> x $ 1" "fourier \<omega> y $ 4 = \<alpha> * fourier \<omega> y $ 1" using ph[OF F, of 1] unfolding m by blast
  obtain \<beta> where \<beta>: "cmod \<beta> = 1" "fourier \<omega> x $ 3 = \<beta> * fourier \<omega> x $ 2" "fourier \<omega> y $ 3 = \<beta> * fourier \<omega> y $ 2" using ph[OF F, of 2] unfolding m by blast
  obtain ca sa :: real where a: "ca * ca + sa * sa = 1" "\<theta>1 = Complex ca sa * Complex ca sa" using unimodular_square[OF 1(1)] by blast
  obtain cb sb :: real where b: "cb * cb + sb * sb = 1" "\<theta>2 = Complex cb sb * Complex cb sb" using unimodular_square[OF 2(1)] by blast
  define c1 s1 c2 s2 where "c1 = Re (\<omega> 1)" and "s1 = Im (\<omega> 1)" and "c2 = Re (\<omega> 2)" and "s2 = Im (\<omega> 2)"
  have w12: "\<omega> 1 = Complex c1 s1" "\<omega> 2 = Complex c2 s2" by (simp_all add: c1_def s1_def c2_def s2_def)
  have w34: "\<omega> 4 = cnj (Complex c1 s1)" "\<omega> 3 = cnj (Complex c2 s2)" unfolding w12[symmetric] cnj_clock[OF p5 \<omega>] m by simp_all
  let ?ea = "Complex ca sa" and ?eb = "Complex cb sb"
  have ea: "cnj ?ea * (?ea * z) = z" and eb: "cnj ?eb * (?eb * z) = z" for z
  proof -
    have "cnj ?ea * ?ea = 1" "cnj ?eb * ?eb = 1" using a(1) b(1) by (simp_all add: complex_eq_iff)
    thus "cnj ?ea * (?ea * z) = z" "cnj ?eb * (?eb * z) = z" by (simp_all add: mult.assoc[symmetric])
  qed
  have tw: "Complex a b * cnj (Complex c d) + cnj (Complex a b) * Complex c d = of_real (2 * (a * c + b * d))"
    "cnj (Complex a b) * cnj (Complex c d) + Complex a b * Complex c d = of_real (2 * (a * c - b * d))" for a b c d
    by (simp_all add: complex_eq_iff)
  let ?r = "complex_of_real (sqrt 5)"
  have four: "fourier \<omega> v $ i * ?r = (\<Sum>u\<in>UNIV. \<omega> (i * u) * v $ u)" for v i by (simp add: fourier_def[OF p5 \<omega>])
  have G: "fourier \<omega> v $ 1 * ?r = v $ 0 + of_real (2 * (c1 * ca + s1 * sa)) * (?ea * v $ 1) + of_real (2 * (c2 * cb + s2 * sb)) * (?eb * v $ 2)"
    "fourier \<omega> v $ 4 * ?r = v $ 0 + of_real (2 * (c1 * ca - s1 * sa)) * (?ea * v $ 1) + of_real (2 * (c2 * cb - s2 * sb)) * (?eb * v $ 2)"
    "fourier \<omega> v $ 2 * ?r = v $ 0 + of_real (2 * (c2 * ca + s2 * sa)) * (?ea * v $ 1) + of_real (2 * (c1 * cb - s1 * sb)) * (?eb * v $ 2)"
    "fourier \<omega> v $ 3 * ?r = v $ 0 + of_real (2 * (c2 * ca - s2 * sa)) * (?ea * v $ 1) + of_real (2 * (c1 * cb + s1 * sb)) * (?eb * v $ 2)"
    if v: "v $ 4 = \<theta>1 * v $ 1" "v $ 3 = \<theta>2 * v $ 2" for v
  proof -
    define q r where "q = ?ea * v $ 1" and "r = ?eb * v $ 2"
    have c: "v $ 1 = cnj ?ea * q" "v $ 2 = cnj ?eb * r" "v $ 4 = ?ea * q" "v $ 3 = ?eb * r"
      unfolding q_def r_def ea eb v a(2) b(2) by (simp_all only: mult.assoc)
    have n: "(4 :: 5) * 2 = 3" "(4 :: 5) * 3 = 2" "(4 :: 5) * 4 = 1" "(2 :: 5) * 2 = 4" "(2 :: 5) * 3 = 1" "(2 :: 5) * 4 = 3"
      "(3 :: 5) * 2 = 1" "(3 :: 5) * 3 = 4" "(3 :: 5) * 4 = 2" by simp_all
    note f = four sum_five c mult_zero_right mult_1 mult_1_right n c5(3) w12 w34
    show "fourier \<omega> v $ 1 * ?r = v $ 0 + of_real (2 * (c1 * ca + s1 * sa)) * (?ea * v $ 1) + of_real (2 * (c2 * cb + s2 * sb)) * (?eb * v $ 2)"
      unfolding q_def[symmetric] r_def[symmetric] tw(1)[symmetric] unfolding f by algebra
    show "fourier \<omega> v $ 4 * ?r = v $ 0 + of_real (2 * (c1 * ca - s1 * sa)) * (?ea * v $ 1) + of_real (2 * (c2 * cb - s2 * sb)) * (?eb * v $ 2)"
      unfolding q_def[symmetric] r_def[symmetric] tw(2)[symmetric] unfolding f by algebra
    show "fourier \<omega> v $ 2 * ?r = v $ 0 + of_real (2 * (c2 * ca + s2 * sa)) * (?ea * v $ 1) + of_real (2 * (c1 * cb - s1 * sb)) * (?eb * v $ 2)"
      unfolding q_def[symmetric] r_def[symmetric] tw[symmetric] unfolding f by algebra
    show "fourier \<omega> v $ 3 * ?r = v $ 0 + of_real (2 * (c2 * ca - s2 * sa)) * (?ea * v $ 1) + of_real (2 * (c1 * cb + s1 * sb)) * (?eb * v $ 2)"
      unfolding q_def[symmetric] r_def[symmetric] tw[symmetric] unfolding f by algebra
  qed
  note Gx = G[OF 1(2) 2(2)] and Gy = G[OF 1(3) 2(3)]
  have n0: "?ea \<noteq> 0" "?eb \<noteq> 0" using a(1) b(1) by (auto simp: complex_eq_iff)
  have g: "(\<omega> 1 + \<omega> 4) \<noteq> (\<omega> 2 + \<omega> 3)" by (rule golden_sums(2)[OF \<omega>])
  have "c1 \<noteq> c2" using g unfolding w12 w34 by (auto simp: complex_eq_iff)
  moreover have "s1 \<noteq> 0"
  proof
    assume "s1 = 0"
    hence "\<omega> (1 + 1) = \<omega> (4 + 1)" unfolding c5(1) w12 w34 by (simp add: complex_eq_iff)
    also have "(4 :: 5) + 1 = 0" by simp
    finally show False unfolding c5(3) c5(4) by simp
  qed
  moreover have "s2 \<noteq> 0"
  proof
    assume "s2 = 0"
    hence "\<omega> (2 + 2) = \<omega> (3 + 2)" unfolding c5(1) w12 w34 by (simp add: complex_eq_iff)
    also have "(3 :: 5) + 2 = 0" by simp
    finally show False unfolding c5(3) c5(4) by simp
  qed
  moreover have "(?ea * x $ 1) * (?eb * y $ 2) - (?eb * x $ 2) * (?ea * y $ 1) \<noteq> 0 \<or> (?eb * x $ 2) * y $ 0 - x $ 0 * (?eb * y $ 2) \<noteq> 0
      \<or> x $ 0 * (?ea * y $ 1) - (?ea * x $ 1) * y $ 0 \<noteq> 0"
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    have "?ea * ?eb * (x $ 1 * y $ 2 - x $ 2 * y $ 1) = 0" "?eb * (x $ 2 * y $ 0 - x $ 0 * y $ 2) = 0" "?ea * (x $ 0 * y $ 1 - x $ 1 * y $ 0) = 0"
      using n by algebra+
    hence z: "x $ 1 * y $ 2 = x $ 2 * y $ 1" "x $ 2 * y $ 0 = x $ 0 * y $ 2" "x $ 0 * y $ 1 = x $ 1 * y $ 0" using n0 by simp_all
    have r: "\<exists>a k. k \<in> {0, 1, 2} \<and> x $ i = a * x $ k \<and> y $ i = a * y $ k" for i
    proof -
      have "i \<in> {0, 1, 2} \<or> i = 3 \<or> i = 4" using UNIV_five by blast
      thus ?thesis
      proof (elim disjE)
        assume "i \<in> {0, 1, 2}" thus ?thesis by (intro exI[of _ 1] exI[of _ i]) simp
      next
        assume "i = 3" thus ?thesis using 2 by blast
      next
        assume "i = 4" thus ?thesis using 1 by blast
      qed
    qed
    have s: "x $ k * y $ l = x $ l * y $ k" if "k \<in> {0, 1, 2}" "l \<in> {0, 1, 2}" for k l
      using that by (elim insertE emptyE) (simp_all only: z)
    have "x $ i * y $ j = x $ j * y $ i" for i j
    proof -
      obtain a k where a: "k \<in> {0, 1, 2}" "x $ i = a * x $ k" "y $ i = a * y $ k" using r by blast
      obtain b l where b: "l \<in> {0, 1, 2}" "x $ j = b * x $ l" "y $ j = b * y $ l" using r by blast
      have "a * b * (x $ k * y $ l) = a * b * (x $ l * y $ k)" unfolding s[OF a(1) b(1)] ..
      thus ?thesis unfolding a(2,3) b(2,3) by (simp only: mult_ac)
    qed
    thus False using ind by blast
  qed
  moreover have "fourier \<omega> v $ 4 * ?r = \<alpha> * (fourier \<omega> v $ 1 * ?r)" if "fourier \<omega> v $ 4 = \<alpha> * fourier \<omega> v $ 1" for v unfolding that by (rule mult.assoc)
  note A = this[OF \<alpha>(2)] this[OF \<alpha>(3)]
  have "fourier \<omega> v $ 3 * ?r = \<beta> * (fourier \<omega> v $ 2 * ?r)" if "fourier \<omega> v $ 3 = \<beta> * fourier \<omega> v $ 2" for v unfolding that by (rule mult.assoc)
  note B = this[OF \<beta>(2)] this[OF \<beta>(3)]
  ultimately have "(sa = 0 \<or> ?ea * x $ 1 = 0 \<and> ?ea * y $ 1 = 0) \<and> (sb = 0 \<or> ?eb * x $ 2 = 0 \<and> ?eb * y $ 2 = 0) \<or> ca = 0 \<and> cb = 0 \<and> x $ 0 = 0 \<and> y $ 0 = 0"
    using two_symmetric_lines[OF a(1) b(1) _ _ _ _ \<alpha>(1) A(1)[unfolded Gx] A(2)[unfolded Gy] \<beta>(1) B(1)[unfolded Gx] B(2)[unfolded Gy]] by blast
  thus ?thesis
  proof
    assume e: "(sa = 0 \<or> ?ea * x $ 1 = 0 \<and> ?ea * y $ 1 = 0) \<and> (sb = 0 \<or> ?eb * x $ 2 = 0 \<and> ?eb * y $ 2 = 0)"
    have "\<theta>1 = 1" if "sa = 0" using a that by (simp add: complex_eq_iff)
    hence "x $ 4 = x $ 1 \<and> y $ 4 = y $ 1" using e n0 unfolding 1 by auto
    moreover have "\<theta>2 = 1" if "sb = 0" using b that by (simp add: complex_eq_iff)
    hence "x $ 3 = x $ 2 \<and> y $ 3 = y $ 2" using e n0 unfolding 2 by auto
    ultimately show ?thesis by blast
  next
    assume o: "ca = 0 \<and> cb = 0 \<and> x $ 0 = 0 \<and> y $ 0 = 0"
    have "\<theta>1 = - 1" "\<theta>2 = - 1" using a b o by (simp_all add: complex_eq_iff)
    thus ?thesis unfolding 1 2 using o by simp
  qed
qed

end

end
