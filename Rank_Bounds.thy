theory Rank_Bounds
  imports Dimension_Four Rank_Lower_Bound Decomposition_Exists
begin

section \<open>Bounds for the entanglement breaking rank\<close>

theorem square_le_rank:
  assumes t: "- 1 \<le> t * real CARD('d::finite)" "t \<le> 1" and d: "CARD('d) \<ge> 2"
  shows "CARD('d) * CARD('d) \<le> entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)"
proof -
  obtain Rs :: "(complex ^ 'd ^ 'd) list" where Rs: "length Rs = entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)" "rank_one_kraus (depolarizing_map t) Rs"
    using entanglement_breaking_rank_attained[OF t] by blast
  have "real CARD('d) + t > 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "t * real CARD('d) \<le> - real CARD('d) * real CARD('d)" by (intro mult_right_mono) simp_all
    moreover have "real CARD('d) * real CARD('d) \<ge> 2 * 2" using d by (intro mult_mono) simp_all
    ultimately show False using t(1) by simp
  qed
  thus ?thesis using square_le_entanglement_breaking_rank[OF Rs(2)] Rs(1) by fastforce
qed

text \<open>In dimension four the value $d^2=16$ is attained at most at $t=0$ and $t=1$.\<close>

theorem entanglement_breaking_rank_four:
  assumes "- 1 / 4 \<le> t" "t < 1" "t \<noteq> 0"
  shows "17 \<le> entanglement_breaking_rank (depolarizing_map t :: complex ^ 4 ^ 4 \<Rightarrow> _)"
proof -
  have "- 1 \<le> t * real CARD(4)" "t \<le> 1" using assms by simp_all
  from entanglement_breaking_rank_attained[OF this] obtain Rs :: "(complex ^ 4 ^ 4) list" where
    Rs: "length Rs = entanglement_breaking_rank (depolarizing_map t :: complex ^ 4 ^ 4 \<Rightarrow> _)" "rank_one_kraus (depolarizing_map t) Rs" by blast
  show ?thesis using no_short_decomposition_four[OF _ _ _ _ Rs(2)] assms Rs(1) by simp
qed

end
