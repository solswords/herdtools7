func main() => integer
begin
    let low = 3;
    let high = 5;
    var probe: integer = low;
    assert probe IN {low..high};
    probe = high;
    assert probe IN {low..high};
    assert !(probe IN {high..low});
    return probe;
end;
