func main() => integer
begin
    var word = '00000000';
    let high = 7;
    let low = 1;
    let payload = '10';
    word[low, high] = payload;
    assert word == '00000010';
    return if word[high, low] == '01' then 1 else 0;
end;
