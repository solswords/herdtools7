func main() => integer
begin
    var word = '10010110';
    let hi = 5;
    let lo = 4;
    let lane = 2;
    let saved = word[hi:lo];
    word[lane*2 +: 2] = '11';
    assert word[lo+:2] == '11';
    return if saved == '01' then 1 else 0;
end;
