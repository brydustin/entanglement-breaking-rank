theory Powers_Of_Two
  imports Two_Value_Orbits Rank_Lower_Bound
begin

section \<open>Dimensions that are powers of two\<close>

text \<open>For $d=2^n\ge8$ and $0\le t\le\frac4{d-4}$ the entanglement breaking rank of $\Phi_t$ is $d^2$.
Put $d=4k$.  The special coordinates are $1+c$ and $1+c'$ with $c=h-k+iq$, $c'=-(k+h)+is$.\<close>

lemma cmod_Complex_sq: "(cmod (Complex a b))\<^sup>2 = a\<^sup>2 + b\<^sup>2"
  by (simp add: cmod_power2)

text \<open>The parameters of the decompositions for $k-2<h\le k$, where $d=4k$.\<close>

lemma special_parameters:
  fixes h k :: real
  assumes k: "2 \<le> k" and h: "k - 2 < h" "h \<le> k"
  defines "e \<equiv> (k - h) * (k + h)" and "u \<equiv> h + k - 2" and "v \<equiv> h - k + 2"
  defines "c \<equiv> Complex (h - k) (sqrt (e * v / u))" and "c' \<equiv> Complex (- (k + h)) (sqrt (e * u / v))"
  defines "N \<equiv> 4 * k + 2 * Re c + (cmod c)\<^sup>2" and "N' \<equiv> 4 * k + 2 * Re c' + (cmod c')\<^sup>2" and "t \<equiv> e * (u * v) / (4 * (k - 1) * h\<^sup>2)"
  shows "(2 * Re c + (cmod c)\<^sup>2) * (2 * Re c' + (cmod c')\<^sup>2) = 4 * e" "(4 * k + 2 * Re c) * (4 * k + 2 * Re c') = 4 * e" "4 * Re c * Re c' = 4 * e" "4 * Im c * Im c' = 4 * e"
    and "N > 0" "N' > 0" "t * (N * N') = (4 * k + t) * (4 * e)" "h < k \<Longrightarrow> 0 < t"
proof -
  have u: "0 < u" and v: "0 < v" and e: "0 \<le> e" and h0: "0 < h" using h k by (simp_all add: u_def v_def e_def)
  define q s where "q = sqrt (e * v / u)" and "s = sqrt (e * u / v)"
  have q2: "q\<^sup>2 = e * v / u" and s2: "s\<^sup>2 = e * u / v" using u v e by (simp_all add: q_def s_def)
  have qs: "q * s = e"
  proof -
    have "q * s = sqrt (e * v / u * (e * u / v))" unfolding q_def s_def by (rule real_sqrt_mult[symmetric])
    also have "e * v / u * (e * u / v) = e\<^sup>2" using u v by (simp add: power2_eq_square)
    finally show ?thesis using e by simp
  qed
  have c: "Re c = h - k" "Im c = q" "Re c' = - (k + h)" "Im c' = s" by (simp_all add: c_def c'_def q_def s_def)
  have m: "(cmod c)\<^sup>2 = (h - k)\<^sup>2 + q\<^sup>2" "(cmod c')\<^sup>2 = (- (k + h))\<^sup>2 + s\<^sup>2" unfolding cmod_power2 c by simp_all
  define A B where "A = 2 * (k - h) * v / u" and "B = 2 * (k + h) * u / v"
  have A: "2 * (h - k) + ((h - k)\<^sup>2 + q\<^sup>2) = A"
  proof -
    have "(2 * (h - k) + (h - k)\<^sup>2) * u + e * v = 2 * (k - h) * v" unfolding u_def v_def e_def by algebra
    thus ?thesis unfolding q2 A_def using u by (simp add: field_simps)
  qed
  have B: "2 * (- (k + h)) + ((- (k + h))\<^sup>2 + s\<^sup>2) = B"
  proof -
    have "(2 * (- (k + h)) + (- (k + h))\<^sup>2) * v + e * u = 2 * (k + h) * u" unfolding u_def v_def e_def by algebra
    thus ?thesis unfolding s2 B_def using v by (simp add: field_simps)
  qed
  have N: "N = 4 * k + A" "N' = 4 * k + B" unfolding N_def N'_def c m A[symmetric] B[symmetric] by simp_all
  have "0 \<le> A" "0 \<le> B" using u v h h0 k by (simp_all add: A_def B_def)
  thus "N > 0" "N' > 0" unfolding N using k by simp_all
  have AB: "A * B = 4 * e" unfolding A_def B_def e_def using u v by (simp add: field_simps)
  thus "(2 * Re c + (cmod c)\<^sup>2) * (2 * Re c' + (cmod c')\<^sup>2) = 4 * e" unfolding c m A B .
  show "(4 * k + 2 * Re c) * (4 * k + 2 * Re c') = 4 * e" "4 * Re c * Re c' = 4 * e" unfolding c e_def by algebra+
  show "4 * Im c * Im c' = 4 * e" unfolding c using qs by simp
  have t: "t * (4 * (k - 1) * h\<^sup>2) = e * (u * v)" unfolding t_def using k h0 by simp
  show "0 < t" if "h < k"
  proof -
    have "0 < e" unfolding e_def using that h0 by simp
    thus ?thesis unfolding t_def using u v k h0 by simp
  qed
  have "(4 * k + A) * u = 4 * k * u + 2 * (k - h) * v" "(4 * k + B) * v = 4 * k * v + 2 * (k + h) * u"
  proof -
    have "A * u = 2 * (k - h) * v" "B * v = 2 * (k + h) * u" using u v by (simp_all add: A_def B_def)
    thus "(4 * k + A) * u = 4 * k * u + 2 * (k - h) * v" "(4 * k + B) * v = 4 * k * v + 2 * (k + h) * u" by (simp_all only: distrib_right)
  qed
  hence "(4 * k + A) * (4 * k + B) * (u * v) = (4 * k * u + 2 * (k - h) * v) * (4 * k * v + 2 * (k + h) * u)" by (metis mult.assoc mult.left_commute)
  also have "\<dots> = 4 * e * (u * v) + 64 * k * (k - 1) * h\<^sup>2" unfolding u_def v_def e_def by algebra
  finally have P: "(4 * k + A) * (4 * k + B) * (u * v) = 4 * e * (u * v) + 64 * k * (k - 1) * h\<^sup>2" .
  have "t * ((4 * k + A) * (4 * k + B)) * (u * v) = t * ((4 * k + A) * (4 * k + B) * (u * v))" by (simp only: mult.assoc)
  also have "\<dots> = t * (4 * e * (u * v)) + 16 * k * (t * (4 * (k - 1) * h\<^sup>2))" unfolding P by algebra
  also have "\<dots> = (4 * k + t) * (4 * e) * (u * v)" unfolding t by algebra
  finally show "t * (N * N') = (4 * k + t) * (4 * e)" unfolding N using u v by simp
qed

lemma decomposition_large_dimension:
  fixes h k t :: real
  assumes G: "binary_group p (z :: 'd::finite) \<omega>" and d: "real CARD('d) = 4 * k"
    and k: "k > 2" and h: "k - 2 < h" "h \<le> k"
    and t: "t * (4 * (k - 1) * h\<^sup>2) = (k\<^sup>2 - h\<^sup>2) * (h\<^sup>2 - (k - 2)\<^sup>2)" and t0: "t \<ge> 0"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map t) Rs"
proof -
  define e where "e = (k - h) * (k + h)"
  define c where "c = Complex (h - k) (sqrt (e * (h - k + 2) / (h + k - 2)))"
  define c' where "c' = Complex (- (k + h)) (sqrt (e * (h + k - 2) / (h - k + 2)))"
  define N where "N = 4 * k + 2 * Re c + (cmod c)\<^sup>2"
  define N' where "N' = 4 * k + 2 * Re c' + (cmod c')\<^sup>2"
  have "4 * (k - 1) * h\<^sup>2 \<noteq> 0" using k h by simp
  moreover have "t * (4 * (k - 1) * h\<^sup>2) = e * ((h + k - 2) * (h - k + 2))" unfolding t e_def by algebra
  hence "e * ((h + k - 2) * (h - k + 2)) = t * (4 * (k - 1) * h\<^sup>2)" by (rule sym)
  ultimately have t': "e * ((h + k - 2) * (h - k + 2)) / (4 * (k - 1) * h\<^sup>2) = t" by (simp only: nonzero_divide_eq_eq not_False_eq_True)
  have k2: "2 \<le> k" using k by simp
  note P = special_parameters[OF k2 h, folded e_def, folded c_def c'_def, folded N_def N'_def, unfolded t']
  show ?thesis
  proof (rule special_vector_decomposition[OF G, where c = c and c' = c' and K = "4 * e" and N = N and N' = N'])
    show "(real CARD('d) + 2 * Re c) * (real CARD('d) + 2 * Re c') = 4 * e" "t * (N * N') = (real CARD('d) + t) * (4 * e)"
      unfolding d by (rule P(2), rule P(7))
    show "N = real CARD('d) + 2 * Re c + (cmod c)\<^sup>2" "N' = real CARD('d) + 2 * Re c' + (cmod c')\<^sup>2" unfolding d N_def N'_def by (rule refl)+
    show "real CARD('d) + t > 0" using k t0 d by simp
  qed (rule P(1) P(3) P(4) P(5) P(6))+
qed

lemma decomposition_dimension_eight:
  assumes G: "binary_group p (z :: 'd::finite) \<omega>" and d: "real CARD('d) = 8" and t: "0 \<le> t" "t \<le> 1"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map t) Rs"
proof -
  define h q where "h = 2 * sqrt (1 - t)" and "q = 2 * sqrt t"
  have h2: "h\<^sup>2 = 4 - 4 * t" and q2: "q\<^sup>2 = 4 * t" using t by (simp_all add: h_def q_def power_mult_distrib)
  have h: "0 \<le> h" "h \<le> 2" using t by (simp_all add: h_def)
  show ?thesis
  proof (rule special_vector_decomposition[OF G, where c = "Complex (h - 2) q" and c' = "Complex (- (2 + h)) q" and K = "16 * t" and N = "12 - 2 * h" and N' = "12 + 2 * h"])
    show "(2 * Re (Complex (h - 2) q) + (cmod (Complex (h - 2) q))\<^sup>2) * (2 * Re (Complex (- (2 + h)) q) + (cmod (Complex (- (2 + h)) q))\<^sup>2) = 16 * t"
      unfolding cmod_Complex_sq complex.sel using h2 q2 by algebra
    show "(real CARD('d) + 2 * Re (Complex (h - 2) q)) * (real CARD('d) + 2 * Re (Complex (- (2 + h)) q)) = 16 * t"
      unfolding d complex.sel using h2 by algebra
    show "4 * Re (Complex (h - 2) q) * Re (Complex (- (2 + h)) q) = 16 * t" unfolding complex.sel using h2 by algebra
    show "4 * Im (Complex (h - 2) q) * Im (Complex (- (2 + h)) q) = 16 * t" unfolding complex.sel using q2 by algebra
    show "12 - 2 * h = real CARD('d) + 2 * Re (Complex (h - 2) q) + (cmod (Complex (h - 2) q))\<^sup>2"
      unfolding cmod_Complex_sq complex.sel d using h2 q2 by algebra
    show "12 + 2 * h = real CARD('d) + 2 * Re (Complex (- (2 + h)) q) + (cmod (Complex (- (2 + h)) q))\<^sup>2"
      unfolding cmod_Complex_sq complex.sel d using h2 q2 by algebra
    show "12 - 2 * h > 0" "12 + 2 * h > 0" "real CARD('d) + t > 0" using h t d by simp_all
    show "t * ((12 - 2 * h) * (12 + 2 * h)) = (real CARD('d) + t) * (16 * t)" unfolding d using h2 by algebra
  qed
qed

lemma parameter_exists:
  fixes k t :: real
  assumes k: "k > 2" and t: "0 \<le> t" "t \<le> 1 / (k - 1)"
  shows "\<exists>h. k - 2 < h \<and> h \<le> k \<and> t * (4 * (k - 1) * h\<^sup>2) = (k\<^sup>2 - h\<^sup>2) * (h\<^sup>2 - (k - 2)\<^sup>2)"
proof -
  define g where "g s = (k\<^sup>2 - s) * (s - (k - 2)\<^sup>2) - t * (4 * (k - 1) * s)" for s
  have le: "k * (k - 2) \<le> k\<^sup>2" using k by (simp add: power2_eq_square)
  have g1: "0 \<le> g (k * (k - 2))"
  proof -
    have "g (k * (k - 2)) = 4 * k * (k - 2) * (1 - t * (k - 1))" unfolding g_def by algebra
    moreover have "t * (k - 1) \<le> 1" using t(2) k by (simp add: field_simps)
    ultimately show ?thesis using k by simp
  qed
  have g2: "g (k\<^sup>2) \<le> 0" unfolding g_def using k t(1) by simp
  have "continuous_on {k * (k - 2)..k\<^sup>2} g" unfolding g_def by (intro continuous_intros)
  from IVT2'[OF g2 g1 le this] obtain s where s: "k * (k - 2) \<le> s" "s \<le> k\<^sup>2" "g s = 0" by blast
  have pos: "0 < k * (k - 2)" using k by simp
  have "(k - 2)\<^sup>2 < k * (k - 2)" using k by (simp add: power2_eq_square)
  hence "k - 2 < sqrt s" using s(1) by (intro real_less_rsqrt) simp
  moreover have "sqrt s \<le> k" using s(2) k by (intro real_le_lsqrt) (use s(1) pos in simp_all)
  moreover have "(sqrt s)\<^sup>2 = s" using s(1) pos by simp
  ultimately show ?thesis using s(3) unfolding g_def by (intro exI[of _ "sqrt s"]) simp
qed

theorem square_decomposition_power_of_two:
  assumes c: "CARD('d::finite) = 2 ^ n" and n: "n \<ge> 3" and t: "0 \<le> t" "t \<le> 4 / (real CARD('d) - 4)"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map t) Rs"
proof -
  obtain p and z :: 'd and \<omega> where G: "binary_group p z \<omega>" using binary_group_exists[OF c] by blast
  show ?thesis
  proof (cases "n = 3")
    case True
    hence d: "real CARD('d) = 8" using c by simp
    show ?thesis by (rule decomposition_dimension_eight[OF G d t(1)]) (use t(2) d in simp)
  next
    case False
    define k where "k = real CARD('d) / 4"
    have "(2 :: nat) ^ 4 \<le> 2 ^ n" using n False by (intro power_increasing) simp_all
    hence "CARD('d) \<ge> 16" using c by simp
    hence k: "k > 2" and d: "real CARD('d) = 4 * k" by (simp_all add: k_def)
    have "4 / (real CARD('d) - 4) = 1 / (k - 1)" unfolding d using k by (simp add: field_simps)
    hence "t \<le> 1 / (k - 1)" using t(2) by simp
    from parameter_exists[OF k t(1) this] obtain h where "k - 2 < h" "h \<le> k" "t * (4 * (k - 1) * h\<^sup>2) = (k\<^sup>2 - h\<^sup>2) * (h\<^sup>2 - (k - 2)\<^sup>2)" by blast
    thus ?thesis by (rule decomposition_large_dimension[OF G d k _ _ _ t(1)])
  qed
qed

theorem entanglement_breaking_rank_power_of_two:
  assumes c: "CARD('d::finite) = 2 ^ n" and n: "n \<ge> 3" and t: "0 \<le> t" "t \<le> 4 / (real CARD('d) - 4)"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
proof -
  obtain Rs :: "(complex ^ 'd ^ 'd) list" where "length Rs = CARD('d) * CARD('d)" "rank_one_kraus (depolarizing_map t) Rs"
    using square_decomposition_power_of_two[OF c n t] by blast
  moreover have "real CARD('d) + t > 0" using t(1) by (simp add: add_pos_nonneg)
  ultimately show ?thesis using entanglement_breaking_rank_square by blast
qed

corollary entanglement_breaking_rank_eight:
  assumes "0 \<le> t" "t \<le> 1"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 8 ^ 8 \<Rightarrow> _) = 64"
  using entanglement_breaking_rank_power_of_two[where 'd = 8 and n = 3 and t = t] assms by simp

end
