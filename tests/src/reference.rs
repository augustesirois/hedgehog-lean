//! The functions under test, copied unchanged from Hedgehog's `programs/hedgehog_margin/src/risk.rs`.

pub const BPS: u64 = 10_000;

pub fn partial_sale_proves_unhealthy(
    proceeds: u64,
    sold: u64,
    total: u64,
    debt: u64,
    haircut_bps: u32,
    maint_bps: u32,
) -> bool {
    if sold == 0 || sold > total || debt == 0 {
        return false;
    }
    let lhs = proceeds as u128 * total as u128 * (BPS - haircut_bps as u64) as u128;
    let rhs = debt as u128 * (BPS + maint_bps as u64) as u128 * sold as u128;
    lhs < rhs
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiquidationSplit {
    pub repay: u64,
    pub bounty: u64,
    pub to_position: u64,
}

pub fn split_liquidation(proceeds: u64, debt: u64, sold: u64, total: u64, bounty_bps: u32) -> LiquidationSplit {
    let debt_share = if total == 0 { debt } else { (debt as u128 * sold as u128).div_ceil(total as u128) as u64 };
    let bounty = ((debt_share as u128 * bounty_bps as u128) / BPS as u128).min(proceeds as u128) as u64;
    let repay = (proceeds - bounty).min(debt);
    LiquidationSplit { repay, bounty, to_position: proceeds - bounty - repay }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Waterfall {
    pub repay_from_proceeds: u64,
    pub to_owner: u64,
    pub from_insurance: u64,
    pub socialized: u64,
}

pub fn settle_waterfall(proceeds: u64, debt: u64, insurance_balance: u64) -> Waterfall {
    if proceeds >= debt {
        return Waterfall { repay_from_proceeds: debt, to_owner: proceeds - debt, from_insurance: 0, socialized: 0 };
    }
    let shortfall = debt - proceeds;
    let from_insurance = shortfall.min(insurance_balance);
    Waterfall {
        repay_from_proceeds: proceeds,
        to_owner: 0,
        from_insurance,
        socialized: shortfall - from_insurance,
    }
}

/// `handle_liquidate`'s use of the three: `None` when the transaction would revert.
pub fn liquidate(p: &[u64; 8]) -> Option<[u64; 5]> {
    let [proceeds, sold, total, debt, haircut, maint, bounty_bps, insurance] = *p;
    if !partial_sale_proves_unhealthy(proceeds, sold, total, debt, haircut as u32, maint as u32) {
        return None;
    }
    let s = split_liquidation(proceeds, debt, sold, total, bounty_bps as u32);
    let remaining_debt = debt - s.repay;
    let (covered, socialized) = if total - sold == 0 && remaining_debt > 0 {
        let w = settle_waterfall(0, remaining_debt, insurance);
        (w.from_insurance, w.socialized)
    } else {
        (0, 0)
    };
    Some([s.repay, s.bounty, s.to_position, covered, socialized])
}
