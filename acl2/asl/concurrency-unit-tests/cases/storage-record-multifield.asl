type Fields of record {a: bits(2), keep: bits(1), b: bits(3)};

func main() => integer
begin
    var r = Fields {a = '00', keep = '1', b = '000'};
    let payload = '10111';
    r.[b, a] = payload;
    assert r.keep == '1';
    return if r.[a, b] == '11101' then 1 else 0;
end;
